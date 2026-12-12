import Osc7501.Store
import Osc7501.Text

/-!
# Parsing a report

Model of how a terminal reads the bytes after `7501;` (revision 0.4), and
proofs about it. `Osc7501/Text.lean` has the rules for `title` and `msg`.

Choices where the specification is silent or unclear:

- a malformed `id` value discards the report, even if another `id` follows
- an `app` over 32 bytes discards the report, as a broken limit; any other
  `app` outside its set is absent
- an earlier value of a repeated key still has to keep the limits on the wire,
  but only the last `title` and `msg` are decoded
- an empty `title` or `msg` is absent
- a malformed pair is skipped before its limits are checked
- `progress` is 1 to 3 digits, so leading zeros are accepted up to that length
-/

namespace Osc7501.Parse

def key (s : String) : Bytes := s.toList.map (·.toNat.toUInt8)

abbrev kState := key "state"
abbrev kId := key "id"
abbrev kKind := key "kind"
abbrev kProgress := key "progress"
abbrev kApp := key "app"
abbrev kTitle := key "title"
abbrev kMsg := key "msg"

def known : List Bytes := [kState, kId, kKind, kProgress, kApp, kTitle, kMsg]

def colon : UInt8 := 0x3a
def equals : UInt8 := 0x3d

/-- `key := [a-z]+` -/
def IsKey (k : Bytes) : Prop := k ≠ [] ∧ ∀ c ∈ k, 0x61 ≤ c ∧ c ≤ 0x7a
instance (k : Bytes) : Decidable (IsKey k) := by unfold IsKey; infer_instance

/-- `value := [A-Za-z0-9_.,+/=-]*` -/
def IsValue (v : Bytes) : Prop :=
  ∀ c ∈ v, IsSegmentByte c ∨ c = 0x2c ∨ c = 0x2f ∨ c = 0x3d
instance (v : Bytes) : Decidable (IsValue v) := by unfold IsValue; infer_instance

/-- `app` is `[A-Za-z0-9_.+-]{1,32}`, the same set as an id segment. -/
abbrev IsApp := IsSegment

def blank (c : UInt8) : Bool := c = 0x20 || c = 0x09

def trim (s : Bytes) : Bytes := ((s.dropWhile blank).reverse.dropWhile blank).reverse

/-- A pair split at its first `=`. `none` when there is no `=` or the key is malformed. -/
def readPair (f : Bytes) : Option (Bytes × Bytes) :=
  match f.dropWhile (· ≠ equals) with
  | [] => none
  | _ :: v =>
    let k := trim (f.takeWhile (· ≠ equals))
    if IsKey k then some (k, trim v) else none

def pairs (params : Bytes) : List (Bytes × Bytes) := (splitOn colon params).filterMap readPair

/-- The pair discards the whole report. -/
def Breaks (p : Bytes × Bytes) : Prop :=
  if IsValue p.2 then
    p.1.length > 16 ∨ (p.1 = kApp ∧ p.2.length > 32) ∨
      (p.1 = kTitle ∧ p.2.length > 256) ∨ (p.1 = kMsg ∧ p.2.length > 2732)
  else p.1 = kId
instance (p : Bytes × Bytes) : Decidable (Breaks p) := by unfold Breaks; infer_instance

/-- "If a key repeats, the last value wins." -/
def lastValue (k : Bytes) : List (Bytes × Bytes) → Option Bytes
  | [] => none
  | p :: r => (lastValue k r).or (if p.1 = k then some p.2 else none)

/-- `some none` is `clear`. -/
def stateOf (v : Bytes) : Option (Option State) :=
  [(key "idle", some State.idle), (key "working", some .working), (key "done", some .done),
    (key "blocked", some .blocked), (key "error", some .error), (key "clear", none)].lookup v

def kindOf (v : Bytes) : Option Kind :=
  [(key "permission", Kind.permission), (key "question", .question), (key "auth", .auth)].lookup v

def percentOf (v : Bytes) : Option Nat :=
  if v ≠ [] ∧ v.length ≤ 3 ∧ ∀ c ∈ v, 0x30 ≤ c ∧ c ≤ 0x39 then
    let n := v.foldl (fun n c => 10 * n + (c.toNat - 0x30)) 0
    if n ≤ 100 then some n else none
  else none

/-- The decoded text of a key, `some none` when absent. `none` discards the report. -/
def textOf (k : Bytes) (max : Nat) (ps : List (Bytes × Bytes)) : Option (Option Bytes) :=
  match lastValue k ps with
  | none | some [] => some none
  | some v => (decodeText max v).map some

def content (ps : List (Bytes × Bytes)) (st : State) (title msg : Option Bytes) : Content where
  state := st
  kind := if st = .blocked then (lastValue kKind ps).bind kindOf else none
  progress := if st.active then (lastValue kProgress ps).bind percentOf else none
  app := (lastValue kApp ps).filter fun v => decide (IsApp v)
  title := title
  msg := msg

/-- No `id` is the root record. An `id` that is there has to match the grammar. -/
def target (ps : List (Bytes × Bytes)) : Option Path :=
  match lastValue kId ps with
  | none => some []
  | some v => parseId v

def parsePairs (all : List (Bytes × Bytes)) : Option Report :=
  if ∃ p ∈ all, Breaks p then none
  else
    let ps := all.filter fun p => decide (IsValue p.2)
    (lastValue kState ps).bind fun v => (stateOf v).bind fun st => (target ps).bind fun id =>
      (textOf kTitle 192 ps).bind fun title => (textOf kMsg 2048 ps).map fun msg =>
        match st with
        | none => .clear id
        | some st => .set id (content ps st title msg)

/-- `ESC ] 7501 ;` and a one-byte terminator take 8 bytes of the 4096. -/
def parse (params : Bytes) : Option Report :=
  if params.length + 8 ≤ 4096 then parsePairs (pairs params) else none

/-! ## Proofs -/

theorem lastValue_append (k : Bytes) (a b : List (Bytes × Bytes)) :
    lastValue k (a ++ b) = (lastValue k b).or (lastValue k a) := by
  induction a with
  | nil => simp [lastValue]
  | cons p a ih => simp [lastValue, ih, Option.or_assoc]

theorem lastValue_eq_none {k : Bytes} {ps : List (Bytes × Bytes)} :
    lastValue k ps = none ↔ ∀ p ∈ ps, p.1 ≠ k := by
  induction ps with
  | nil => simp [lastValue]
  | cons p ps ih => simp [lastValue, ih, and_comm]

/-- PARSE-1: the value read for a key is the last one given. -/
theorem lastValue_eq_some {k v : Bytes} {ps : List (Bytes × Bytes)} :
    lastValue k ps = some v ↔ ∃ a b, ps = a ++ (k, v) :: b ∧ ∀ p ∈ b, p.1 ≠ k := by
  constructor
  · intro h
    induction ps with
    | nil => simp [lastValue] at h
    | cons p ps ih =>
      simp only [lastValue] at h
      cases hl : lastValue k ps with
      | some w =>
        rw [hl] at h
        obtain ⟨a, b, rfl, hb⟩ := ih (by rw [hl]; simpa using h)
        exact ⟨p :: a, b, rfl, hb⟩
      | none =>
        rw [hl] at h
        obtain ⟨k', v'⟩ := p
        simp only [Option.none_or] at h
        split at h
        · next hk => cases h; cases hk; exact ⟨[], ps, rfl, lastValue_eq_none.1 hl⟩
        · cases h
  · rintro ⟨a, b, rfl, hb⟩
    rw [lastValue_append]
    simp [lastValue, lastValue_eq_none.2 hb]

/-- A pair that has no effect: it breaks nothing, and is malformed or unknown. -/
def Inert (p : Bytes × Bytes) : Prop := ¬ Breaks p ∧ (IsValue p.2 → p.1 ∉ known)

theorem parsePairs_inert {p : Bytes × Bytes} (h : Inert p) (a b : List (Bytes × Bytes)) :
    parsePairs (a ++ p :: b) = parsePairs (a ++ b) := by
  have hb : (∃ q ∈ a ++ p :: b, Breaks q) ↔ ∃ q ∈ a ++ b, Breaks q := by
    constructor
    · rintro ⟨q, hq, hbr⟩
      simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | hq
      · exact ⟨q, by simp [hq], hbr⟩
      · exact absurd hbr h.1
      · exact ⟨q, by simp [hq], hbr⟩
    · rintro ⟨q, hq, hbr⟩
      refine ⟨q, ?_, hbr⟩
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      rcases hq with hq | hq <;> simp [hq]
  have hl : ∀ k ∈ known,
      lastValue k ((a ++ p :: b).filter fun q => decide (IsValue q.2)) =
        lastValue k ((a ++ b).filter fun q => decide (IsValue q.2)) := by
    intro k hk
    by_cases hv : IsValue p.2
    · have hne : p.1 ≠ k := fun he => h.2 hv (he ▸ hk)
      simp [List.filter_append, hv, lastValue_append, lastValue, hne]
    · simp [List.filter_append, hv]
  simp only [parsePairs, hb, target, content, textOf, hl kState (by simp [known]),
    hl kId (by simp [known]), hl kKind (by simp [known]), hl kProgress (by simp [known]),
    hl kApp (by simp [known]), hl kTitle (by simp [known]), hl kMsg (by simp [known])]

/-- PARSE-2: a field without `=`, with a malformed key, with a malformed value (other than
an id's) or with an unknown key (of legal length) does not change how the rest is read. -/
theorem parse_ignores {f : Bytes} (a b : Bytes) (hc : colon ∉ f)
    (hf : ∀ p, readPair f = some p → Inert p)
    (hlen : (a ++ colon :: (f ++ colon :: b)).length + 8 ≤ 4096) :
    parse (a ++ colon :: (f ++ colon :: b)) = parse (a ++ colon :: b) := by
  have hlen' : (a ++ colon :: b).length + 8 ≤ 4096 := by simp at hlen ⊢; omega
  simp only [parse, hlen, hlen', ite_true, pairs, splitOn_append, splitOn_of_not_mem hc,
    List.filterMap_append]
  cases hr : readPair f with
  | none => simp [hr]
  | some p => simpa [hr] using parsePairs_inert (hf p hr) _ _

/-- What every accepted report looks like. -/
theorem parse_eq_some {params : Bytes} {r : Report} (h : parse params = some r) :
    params.length + 8 ≤ 4096 ∧ (∀ p ∈ pairs params, ¬ Breaks p) ∧
      ∃ ps, ps = (pairs params).filter (fun p => decide (IsValue p.2)) ∧
      ∃ v st id title msg, lastValue kState ps = some v ∧ stateOf v = some st ∧
        target ps = some id ∧ textOf kTitle 192 ps = some title ∧ textOf kMsg 2048 ps = some msg ∧
        r = match st with
          | none => .clear id
          | some st => .set id (content ps st title msg) := by
  unfold parse at h
  split at h
  · next hl =>
    unfold parsePairs at h
    split at h
    · cases h
    · next hb =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨v, hv, st, hst, id, hid, title, ht, msg, hm, hr⟩ := h
      exact ⟨hl, fun p hp hbr => hb ⟨p, hp, hbr⟩, _, rfl, v, st, id, title, msg,
        hv, hst, hid, ht, hm,
        by cases st <;> exact hr.symm⟩
  · cases h

/-- PARSE-3: a report over a limit, or with a malformed id value, is discarded whole. -/
theorem parse_discards {params : Bytes}
    (h : 4096 < params.length + 8 ∨ ∃ p ∈ pairs params, Breaks p) : parse params = none := by
  cases hp : parse params with
  | none => rfl
  | some r =>
    obtain ⟨hl, hb, _⟩ := parse_eq_some hp
    rcases h with h | ⟨p, hm, hbr⟩
    · omega
    · exact absurd hbr (hb p hm)

def Report.target : Report → Path
  | .set id _ | .clear id => id

/-- PARSE-4: an accepted report addresses the root only when no `id` was given, and otherwise
a path that one of them spells in the grammar. It never falls back to the root. -/
theorem parse_target {params : Bytes} {r : Report} (h : parse params = some r) :
    (Report.target r = [] ∧ ∀ p ∈ pairs params, p.1 ≠ kId) ∨
      ∃ v, (kId, v) ∈ pairs params ∧ IsId v (Report.target r) := by
  obtain ⟨_, hb, ps, hps, _, st, id, _, _, _, _, hid, _, _, hr⟩ := parse_eq_some h
  have ht : Report.target r = id := by rw [hr]; cases st <;> rfl
  rw [ht]
  unfold target at hid
  split at hid
  · next hn =>
    cases hid
    refine .inl ⟨rfl, fun p hp hk => ?_⟩
    by_cases hv : IsValue p.2
    · exact lastValue_eq_none.1 hn p (by rw [hps]; simp [hp, hv]) hk
    · exact hb p hp (by simp [Breaks, hv, hk])
  · next v hv =>
    obtain ⟨a, b, he, _⟩ := lastValue_eq_some.1 hv
    have : (kId, v) ∈ ps := by rw [he]; simp
    rw [hps] at this
    exact .inr ⟨v, (List.mem_filter.1 this).1, (parseId_eq_some_iff _ _).1 hid⟩

theorem percentOf_le {v : Bytes} {n : Nat} (h : percentOf v = some n) : n ≤ 100 := by
  unfold percentOf at h
  split at h
  · simp only at h
    split at h
    · cases h; assumption
    · cases h
  · cases h

/-- PARSE-5: the keys of an accepted report are legal: `kind` only with `blocked`, `progress`
only with `working` or `blocked` and at most 100, `app` inside its set and limit. -/
theorem parse_content {params : Bytes} {id : Path} {c : Content}
    (h : parse params = some (.set id c)) :
    (c.kind ≠ none → c.state = .blocked) ∧
      (∀ n, c.progress = some n → n ≤ 100 ∧ (c.state = .working ∨ c.state = .blocked)) ∧
      (∀ a, c.app = some a → IsApp a) := by
  obtain ⟨_, _, ps, _, _, st, id', _, _, _, _, _, _, _, hr⟩ := parse_eq_some h
  cases st with
  | none => cases hr
  | some st =>
    cases hr
    refine ⟨fun hk => ?_, fun n hn => ?_, fun a ha => ?_⟩
    · by_cases hs : st = .blocked
      · exact hs
      · simp [content, hs] at hk
    · simp only [content] at hn ⊢
      split at hn
      · next hs =>
        obtain ⟨v, _, hv⟩ := Option.bind_eq_some_iff.1 hn
        exact ⟨percentOf_le hv, by cases st <;> simp_all [State.active]⟩
      · cases hn
    · simp only [content, Option.filter_eq_some_iff, decide_eq_true_eq] at ha
      exact ha.2

/-- PARSE-6: an `app` outside its set is absent, whatever came before it. -/
theorem parse_app_outside_set {params v : Bytes} {id : Path} {c : Content}
    (h : parse params = some (.set id c))
    (hv : lastValue kApp ((pairs params).filter fun p => decide (IsValue p.2)) = some v)
    (ha : ¬ IsApp v) : c.app = none := by
  obtain ⟨_, _, ps, rfl, _, st, id', _, _, _, _, _, _, _, hr⟩ := parse_eq_some h
  cases st with
  | none => cases hr
  | some st => cases hr; simp [content, hv, ha]

theorem textOf_isText {k : Bytes} {max : Nat} {ps : List (Bytes × Bytes)} {t : Bytes}
    (h : textOf k max ps = some (some t)) : IsText max t := by
  unfold textOf at h
  split at h
  · cases h
  · cases h
  · obtain ⟨t', ht, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact decodeText_isText ht

/-- PARSE-7: the `title` and `msg` of an accepted report are UTF-8 without control
characters, within the decoded limits. -/
theorem parse_text {params : Bytes} {id : Path} {c : Content}
    (h : parse params = some (.set id c)) :
    (∀ t, c.title = some t → IsText 192 t) ∧ (∀ t, c.msg = some t → IsText 2048 t) := by
  obtain ⟨_, _, ps, _, _, st, id', title, msg, _, _, _, ht, hm, hr⟩ := parse_eq_some h
  cases st with
  | none => cases hr
  | some st =>
    cases hr
    exact ⟨fun t he => textOf_isText (by rw [ht]; exact congrArg some he),
      fun t he => textOf_isText (by rw [hm]; exact congrArg some he)⟩

/-- PARSE-8: a `title` or `msg` that does not decode to such a text discards the report whole,
even a `clear`. -/
theorem parse_discards_text {params v : Bytes} {k : Bytes} {max : Nat}
    (hk : (k = kTitle ∧ max = 192) ∨ (k = kMsg ∧ max = 2048))
    (hv : lastValue k ((pairs params).filter fun p => decide (IsValue p.2)) = some v)
    (hne : v ≠ []) (hd : ∀ t, decodeBase64 v = some t → ¬ IsText max t) :
    parse params = none := by
  have hn : textOf k max ((pairs params).filter fun p => decide (IsValue p.2)) = none := by
    have : decodeText max v = none := by
      cases h : decodeText max v with
      | none => rfl
      | some t => exact absurd (decodeText_isText h) (hd t (Option.filter_eq_some_iff.1 h).1)
    unfold textOf
    rw [hv]
    cases v with
    | nil => exact absurd rfl hne
    | cons => simp [this]
  cases hp : parse params with
  | none => rfl
  | some r =>
    obtain ⟨_, _, ps, rfl, _, _, _, _, _, _, _, _, ht, hm, _⟩ := parse_eq_some hp
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hn] at ht; cases ht
    · rw [hn] at hm; cases hm

end Osc7501.Parse
