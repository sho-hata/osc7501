import Osc7501.Encode

/-!
Runs the model for the Go differential test. Each input line is a command and
gets one output line. Byte strings are in hex, `-` is the empty one.

    valid ID            -> 1 | 0
    contains ID ID      -> 1 | 0
    new LIMIT           -> RECORDS
    set STATE ID KIND PROGRESS APP TITLE MSG -> RECORDS
    clear ID            -> RECORDS
    end | reset         -> RECORDS
    encode clear ID | encode STATE ID KIND PROGRESS APP TITLE MSG -> reject | SEQUENCE
    parse PARAMS        -> discard | clear ID | set ID,STATE,KIND,PROGRESS,APP,TITLE,MSG

RECORDS is sorted by id, one `ID,STATE,KIND,PROGRESS,APP,TITLE,MSG;` per record.
-/

open Osc7501

def hexDigit (n : UInt8) : Char :=
  Char.ofNat (if n < 10 then 0x30 + n.toNat else 0x57 + n.toNat)

def toHex (b : Bytes) : String :=
  if b.isEmpty then "-" else String.ofList (b.flatMap fun c => [hexDigit (c / 16), hexDigit (c % 16)])

def hexVal (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 0x30).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 0x57).toUInt8
  else none

def ofHex (s : String) : Option Bytes :=
  let rec go : List Char → Option Bytes
    | [] => some []
    | a :: b :: r => do return (16 * (← hexVal a) + (← hexVal b)) :: (← go r)
    | [_] => none
  if s = "-" then some [] else go s.toList

/-- An id on the wire; the empty one stands for "no id key". -/
def ofId (s : String) : Option Path := do
  let b ← ofHex s
  if b.isEmpty then some [] else parseId b

def text (s : String) : Option (Option Bytes) := do
  let b ← ofHex s
  return if b.isEmpty then none else some b

def states : List (String × State) :=
  [("idle", .idle), ("working", .working), ("done", .done), ("blocked", .blocked), ("error", .error)]

def kinds : List (String × Option Kind) :=
  [("-", none), ("permission", some .permission), ("question", some .question), ("auth", some .auth)]

def nameOf {α} [DecidableEq α] (l : List (String × α)) (a : α) : String :=
  ((l.find? (·.2 = a)).map (·.1)).getD "?"

def bytesLE : Bytes → Bytes → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: r, b :: t => a < b || (a == b && bytesLE r t)

def fields (id : Path) (c : Content) (app : Option Bytes) : String :=
  ",".intercalate [toHex (join id), nameOf states c.state, nameOf kinds c.kind,
    (c.progress.map toString).getD "-", toHex (app.getD []),
    toHex (c.title.getD []), toHex (c.msg.getD [])]

def renderReport : Option Report → String
  | none => "discard"
  | some (.clear id) => "clear " ++ toHex (join id)
  | some (.set id c) => "set " ++ fields id c c.app

def render (s : Store) : String :=
  let es := (s.entries.map fun e => (join e.id, e)).mergeSort fun a b => bytesLE a.1 b.1
  String.join <| es.map fun (_, e) => fields e.id e.content (s.app e.id) ++ ";"

def bit (b : Bool) : String := if b then "1" else "0"

def content (st k p app title msg : String) : Option Content := do
  let progress ← if p = "-" then some none else p.toNat?.map some
  return { state := ← states.lookup st, kind := ← kinds.lookup k, progress,
           app := ← text app, title := ← text title, msg := ← text msg }

/-- An id outside the grammar has no path, so it is rejected here. -/
def encodeLine (id : String) (report : Path → Report) : String :=
  match (ofId id).bind fun p => Parse.encode (report p) with
  | none => "reject"
  | some b => toHex b

def step (s : Store) (line : String) : Option (Store × String) := do
  let upd (s : Store) := (s, render s)
  match line.splitOn " " with
  | ["valid", a] => return (s, bit (ofId a).isSome)
  | ["contains", a, b] => return (s, bit (containsBytes (← ofHex a) (← ofHex b)))
  | ["new", n] => return upd (Store.new (← n.toNat?))
  | ["set", st, id, k, p, app, title, msg] =>
    return upd <| s.apply <| .set (← ofId id) (← content st k p app title msg)
  | ["clear", id] => return upd (s.apply (.clear (← ofId id)))
  | ["encode", "clear", id] => return (s, encodeLine id .clear)
  | ["encode", st, id, k, p, app, title, msg] =>
    let c ← content st k p app title msg
    return (s, encodeLine id (.set · c))
  | ["parse", p] => return (s, renderReport (Parse.parse (← ofHex p)))
  | ["end"] => return upd s.endActive
  | ["reset"] => return upd s.reset
  | _ => none

partial def loop (stdin stdout : IO.FS.Stream) (s : Store) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let (s, out) ← match step s (line.trimAsciiEnd.toString) with
    | some r => pure r
    | none => throw <| IO.userError s!"bad command: {line}"
  stdout.putStrLn out
  stdout.flush
  loop stdin stdout s

def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout) (Store.new 0)
