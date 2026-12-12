import Osc7501.Parse
import Osc7501.Base64

/-!
# Encoding a report

Model of how a program writes a report, and the proof that a terminal reads
back exactly what was written.

Choices where the specification is silent: the order of the pairs, complete
base64 padding, and `ESC \` as the terminator.
-/

namespace Osc7501.Parse

/-! ## What may be sent -/

def IsPath (p : Path) : Prop :=
  (∀ seg ∈ p, IsSegment seg) ∧ p.length ≤ 8 ∧ (join p).length ≤ 128
instance (p : Path) : Decidable (IsPath p) := by unfold IsPath; infer_instance

/-- Every key is one that a terminal keeps. -/
def Content.Legal (c : Content) : Prop :=
  (c.kind ≠ none → c.state = .blocked) ∧
    (∀ n ∈ c.progress, n ≤ 100 ∧ c.state.active = true) ∧
    (∀ a ∈ c.app, IsApp a) ∧
    (∀ t ∈ c.title, t ≠ [] ∧ IsText 192 t) ∧
    (∀ t ∈ c.msg, t ≠ [] ∧ IsText 2048 t)

def Report.Legal : Report → Prop
  | .clear id => IsPath id
  | .set id c => IsPath id ∧ Content.Legal c

instance (max : Nat) (t : Bytes) : Decidable (IsText max t) :=
  decidable_of_iff _ (checkText_iff max t)
instance (c : Content) : Decidable (Content.Legal c) := by unfold Content.Legal; infer_instance
instance : (r : Report) → Decidable (Report.Legal r)
  | .clear _ => by unfold Report.Legal; infer_instance
  | .set _ _ => by unfold Report.Legal; infer_instance

/-! ## Executable model -/

def stateName : State → Bytes
  | .idle => key "idle"
  | .working => key "working"
  | .done => key "done"
  | .blocked => key "blocked"
  | .error => key "error"

def kindName : Kind → Bytes
  | .permission => key "permission"
  | .question => key "question"
  | .auth => key "auth"

/-- Decimal digits of a number up to 100. -/
def digits (n : Nat) : Bytes :=
  let d (n : Nat) := (0x30 + n % 10).toUInt8
  if n < 10 then [d n] else if n < 100 then [d (n / 10), d n] else [d (n / 100), d (n / 10), d n]

def opt (k : Bytes) : Option Bytes → List (Bytes × Bytes)
  | none => []
  | some v => [(k, v)]

def idPair (id : Path) : List (Bytes × Bytes) := opt kId (if id = [] then none else some (join id))

def toPairs : Report → List (Bytes × Bytes)
  | .clear id => (kState, key "clear") :: idPair id
  | .set id c =>
    (kState, stateName c.state) :: (idPair id ++ opt kKind (c.kind.map kindName) ++
      opt kProgress (c.progress.map digits) ++ opt kApp c.app ++
      opt kTitle (c.title.map encodeBase64) ++ opt kMsg (c.msg.map encodeBase64))

def body : List (Bytes × Bytes) → Bytes
  | [] => []
  | [p] => p.1 ++ equals :: p.2
  | p :: q :: r => (p.1 ++ equals :: p.2) ++ colon :: body (q :: r)

/-- `ESC ] 7501 ;` -/
def introducer : Bytes := [0x1b, 0x5d, 0x37, 0x35, 0x30, 0x31, 0x3b]
/-- `ESC \` -/
def terminator : Bytes := [0x1b, 0x5c]

def encode (r : Report) : Option Bytes :=
  if Report.Legal r then some (introducer ++ body (toPairs r) ++ terminator) else none

/-! ## Reading the pairs back -/

/-- A pair that survives the wire. -/
def Clean (p : Bytes × Bytes) : Prop := IsKey p.1 ∧ IsValue p.2

theorem dropWhile_blank {s : Bytes} (h : ∀ c ∈ s, blank c = false) : s.dropWhile blank = s := by
  cases s with
  | nil => rfl
  | cons c s => simp [h c (by simp)]

theorem trim_eq {s : Bytes} (h : ∀ c ∈ s, blank c = false) : trim s = s := by
  unfold trim
  rw [dropWhile_blank h, dropWhile_blank (by simpa using h), List.reverse_reverse]

theorem keyByte {c : UInt8} (h : 0x61 ≤ c ∧ c ≤ 0x7a) :
    c ≠ equals ∧ c ≠ colon ∧ blank c = false := by
  revert c; decide

theorem valueByte {c : UInt8} (h : IsSegmentByte c ∨ c = 0x2c ∨ c = 0x2f ∨ c = 0x3d) :
    c ≠ colon ∧ blank c = false := by
  revert c; decide

theorem readPair_wire {p : Bytes × Bytes} (h : Clean p) :
    readPair (p.1 ++ equals :: p.2) = some p := by
  have hk : ∀ c ∈ p.1, (decide (c ≠ equals)) = true := fun c hc => by
    simpa using (keyByte (h.1.2 c hc)).1
  have h1 : (p.1 ++ equals :: p.2).takeWhile (· ≠ equals) = p.1 := by
    rw [List.takeWhile_append_of_pos hk]; simp
  have h2 : (p.1 ++ equals :: p.2).dropWhile (· ≠ equals) = equals :: p.2 := by
    rw [List.dropWhile_append_of_pos hk]; simp
  have t1 := trim_eq fun c hc => (keyByte (h.1.2 c hc)).2.2
  have t2 := trim_eq fun c hc => (valueByte (h.2 c hc)).2
  simp only [readPair, h1, h2, t1, t2, h.1, ite_true]

theorem colon_not_mem_wire {p : Bytes × Bytes} (h : Clean p) : colon ∉ p.1 ++ equals :: p.2 := by
  simp only [List.mem_append, List.mem_cons, not_or]
  exact ⟨fun hm => (keyByte (h.1.2 _ hm)).2.1 rfl, by decide,
    fun hm => (valueByte (h.2 _ hm)).1 rfl⟩

theorem pairs_body {ps : List (Bytes × Bytes)} (hne : ps ≠ []) (h : ∀ p ∈ ps, Clean p) :
    pairs (body ps) = ps := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons p ps ih =>
    have hp := h p (by simp)
    cases ps with
    | nil =>
      simp [pairs, body, splitOn_of_not_mem (colon_not_mem_wire hp), readPair_wire hp]
    | cons q r =>
      have := ih (by simp) fun x hx => h x (List.mem_cons_of_mem _ hx)
      unfold pairs at this ⊢
      rw [body, splitOn_append, splitOn_of_not_mem (colon_not_mem_wire hp), List.filterMap_append,
        this]
      simp [readPair_wire hp]

/-! ## Reading the values back -/

theorem stateOf_stateName (s : State) : stateOf (stateName s) = some (some s) := by
  cases s <;> decide

theorem kindOf_kindName (k : Kind) : kindOf (kindName k) = some k := by cases k <;> decide

theorem digits_spec : ∀ n < 101, percentOf (digits n) = some n ∧ IsValue (digits n) ∧
    (digits n).length ≤ 3 := by decide

theorem isValue_of_segment {s : Bytes} (h : IsSegment s) : IsValue s :=
  fun c hc => .inl (h.2.2 c hc)

theorem isValue_join {p : Path} (h : ∀ seg ∈ p, IsSegment seg) : IsValue (join p) := by
  induction p with
  | nil => simp [join, IsValue]
  | cons s r ih =>
    have hs := isValue_of_segment (h s (by simp))
    cases r with
    | nil => exact hs
    | cons t r =>
      rw [join_cons _ (by simp)]
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact hs c hc
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact .inr (.inr (.inl rfl))
        · exact ih (fun seg hm => h seg (List.mem_cons_of_mem _ hm)) c hc

theorem isValue_encodeBase64 (t : Bytes) : IsValue (encodeBase64 t) := fun c hc => by
  rcases mem_encodeBase64 hc with h | h | h
  · exact .inl h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem encodeBase64_ne_nil {t : Bytes} (h : t ≠ []) : encodeBase64 t ≠ [] := by
  intro he
  have := length_encodeBase64 t
  have : 0 < t.length := List.length_pos_iff.2 h
  simp [he] at *
  omega

theorem decodeText_encode {max : Nat} {t : Bytes} (h : IsText max t) :
    decodeText max (encodeBase64 t) = some t := by
  simp [decodeText, decode_encodeBase64, (checkText_iff max t).2 h]

theorem lastValue_opt (k k' : Bytes) (o : Option Bytes) :
    lastValue k (opt k' o) = if k' = k then o else none := by
  cases o <;> simp [opt, lastValue]

theorem mem_opt {k : Bytes} {o : Option Bytes} {p : Bytes × Bytes} :
    p ∈ opt k o ↔ p.1 = k ∧ o = some p.2 := by
  cases o with
  | none => simp [opt]
  | some v => obtain ⟨a, b⟩ := p; simp [opt, eq_comm]

/-- A pair that a terminal neither skips nor discards. -/
def Good (p : Bytes × Bytes) : Prop := Clean p ∧ ¬ Breaks p

theorem good_of {k v : Bytes} (hk : IsKey k) (hl : k.length ≤ 16) (hv : IsValue v)
    (ha : k = kApp → v.length ≤ 32) (ht : k = kTitle → v.length ≤ 256)
    (hm : k = kMsg → v.length ≤ 2732) : Good (k, v) := by
  refine ⟨⟨hk, hv⟩, ?_⟩
  simp only [Breaks, hv, ite_true, not_or, not_and, Nat.not_lt, gt_iff_lt]
  exact ⟨hl, ha, ht, hm⟩

theorem other {k k' : Bytes} {p : Prop} (h : k ≠ k') : k = k' → p := fun he => absurd he h

theorem good_idPair {id : Path} (h : IsPath id) : ∀ p ∈ idPair id, Good p := by
  rintro ⟨k, v⟩ hp
  obtain ⟨rfl, hv⟩ := mem_opt.1 hp
  split at hv
  · cases hv
  · cases hv
    exact good_of (by decide) (by decide) (isValue_join h.1) (other (by decide)) (other (by decide)) (other (by decide))

theorem good_toPairs {r : Report} (h : Report.Legal r) : ∀ p ∈ toPairs r, Good p := by
  cases r with
  | clear id =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact good_of (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact good_idPair h p hp
  | set id c =>
    obtain ⟨hid, _, hprog, happ, htitle, hmsg⟩ := h
    rintro ⟨k, v⟩ hp
    simp only [toPairs, List.mem_cons, List.mem_append, mem_opt, Option.map_eq_some_iff] at hp
    rcases hp with hp | ((((hp | ⟨rfl, kd, _, rfl⟩) | ⟨rfl, n, hn, rfl⟩) | ⟨rfl, ha⟩) |
      ⟨rfl, t, ht, rfl⟩) | ⟨rfl, t, ht, rfl⟩
    · cases hp
      refine good_of (by decide) (by decide) ?_ (other (by decide)) (other (by decide))
        (other (by decide))
      cases c.state <;> decide
    · exact good_idPair hid _ hp
    · refine good_of (by decide) (by decide) ?_ (other (by decide)) (other (by decide))
        (other (by decide))
      cases kd <;> decide
    · exact good_of (by decide) (by decide)
        (digits_spec n (Nat.lt_succ_of_le (hprog n hn).1)).2.1 (other (by decide)) (other (by decide))
        (other (by decide))
    · have := happ v ha
      exact good_of (by decide) (by decide) (isValue_of_segment this) (fun _ => this.2.1)
        (other (by decide)) (other (by decide))
    · refine good_of (by decide) (by decide) (isValue_encodeBase64 t) (other (by decide))
        (fun _ => ?_) (other (by decide))
      have := (htitle t ht).2.1; rw [length_encodeBase64]; omega
    · refine good_of (by decide) (by decide) (isValue_encodeBase64 t) (other (by decide))
        (other (by decide)) (fun _ => ?_)
      have := (hmsg t ht).2.1; rw [length_encodeBase64]; omega

theorem parseId_join {id : Path} (h : IsPath id) (hne : id ≠ []) : parseId (join id) = some id :=
  (parseId_eq_some_iff _ _).2 ⟨rfl, hne, h.1, h.2.1, h.2.2⟩

theorem textOf_encode {k : Bytes} {max : Nat} {ps : List (Bytes × Bytes)} {o : Option Bytes}
    (hl : lastValue k ps = o.map encodeBase64) (h : ∀ t ∈ o, t ≠ [] ∧ IsText max t) :
    textOf k max ps = some o := by
  unfold textOf
  rw [hl]
  cases o with
  | none => rfl
  | some t =>
    obtain ⟨hne, ht⟩ := h t rfl
    have hd := decodeText_encode ht
    cases he : encodeBase64 t with
    | nil => exact absurd he (encodeBase64_ne_nil hne)
    | cons => rw [he] at hd; simp [he, hd]

theorem target_of {ps : List (Bytes × Bytes)} {id : Path} (h : IsPath id)
    (hl : lastValue kId ps = if id = [] then none else some (join id)) : target ps = some id := by
  unfold target
  rw [hl]
  by_cases he : id = []
  · simp [he]
  · simp [he, parseId_join h he]

theorem parsePairs_toPairs {r : Report} (h : Report.Legal r) : parsePairs (toPairs r) = some r := by
  have hg := good_toPairs h
  have hb : ¬ ∃ p ∈ toPairs r, Breaks p := fun ⟨p, hp, hbr⟩ => (hg p hp).2 hbr
  have hf : (toPairs r).filter (fun p => decide (IsValue p.2)) = toPairs r :=
    List.filter_eq_self.2 fun p hp => by simpa using (hg p hp).1.2
  simp only [parsePairs, hb, ite_false, hf]
  cases r with
  | clear id =>
    have l (k : Bytes) : lastValue k (toPairs (.clear id)) =
        (lastValue k (idPair id)).or (if kState = k then some (key "clear") else none) := rfl
    have l1 : lastValue kState (toPairs (.clear id)) = some (key "clear") := by
      rw [l, idPair, lastValue_opt]; rfl
    have l2 := target_of (ps := toPairs (.clear id)) h (by
      rw [l, idPair, lastValue_opt]; simp [show kState ≠ kId by decide])
    have l3 : textOf kTitle 192 (toPairs (.clear id)) = some none := textOf_encode (o := none) (by
      rw [l, idPair, lastValue_opt]
      simp [show kState ≠ kTitle by decide, show kId ≠ kTitle by decide]) (by simp)
    have l4 : textOf kMsg 2048 (toPairs (.clear id)) = some none := textOf_encode (o := none) (by
      rw [l, idPair, lastValue_opt]
      simp [show kState ≠ kMsg by decide, show kId ≠ kMsg by decide]) (by simp)
    have l5 : stateOf (key "clear") = some none := by decide
    simp [l1, l2, l3, l4, l5]
  | set id c =>
    obtain ⟨hid, hkind, hprog, happ, htitle, hmsg⟩ := h
    have l (k : Bytes) : lastValue k (toPairs (.set id c)) =
        ((((((if kMsg = k then c.msg.map encodeBase64 else none).or
          (if kTitle = k then c.title.map encodeBase64 else none)).or
          (if kApp = k then c.app else none)).or
          (if kProgress = k then c.progress.map digits else none)).or
          (if kKind = k then c.kind.map kindName else none)).or
          (if kId = k then (if id = [] then none else some (join id)) else none)).or
          (if kState = k then some (stateName c.state) else none) := by
      simp only [toPairs, lastValue, lastValue_append, lastValue_opt, idPair, Option.or_assoc]
    have l1 : lastValue kState (toPairs (.set id c)) = some (stateName c.state) := by
      rw [l]; rfl
    have l2 := target_of (ps := toPairs (.set id c)) hid (by
      rw [l]; simp [show kMsg ≠ kId by decide, show kTitle ≠ kId by decide,
        show kApp ≠ kId by decide, show kProgress ≠ kId by decide, show kKind ≠ kId by decide,
        show kState ≠ kId by decide])
    have l3 := textOf_encode (k := kTitle) (max := 192) (ps := toPairs (.set id c)) (o := c.title)
      (by rw [l]; simp [show kMsg ≠ kTitle by decide, show kApp ≠ kTitle by decide,
        show kProgress ≠ kTitle by decide, show kKind ≠ kTitle by decide,
        show kId ≠ kTitle by decide, show kState ≠ kTitle by decide]) htitle
    have l4 := textOf_encode (k := kMsg) (max := 2048) (ps := toPairs (.set id c)) (o := c.msg)
      (by rw [l]; simp [show kTitle ≠ kMsg by decide, show kApp ≠ kMsg by decide,
        show kProgress ≠ kMsg by decide, show kKind ≠ kMsg by decide,
        show kId ≠ kMsg by decide, show kState ≠ kMsg by decide]) hmsg
    have l5 : lastValue kKind (toPairs (.set id c)) = c.kind.map kindName := by
      rw [l]; simp [show kMsg ≠ kKind by decide, show kTitle ≠ kKind by decide,
        show kApp ≠ kKind by decide, show kProgress ≠ kKind by decide,
        show kId ≠ kKind by decide, show kState ≠ kKind by decide]
    have l6 : lastValue kProgress (toPairs (.set id c)) = c.progress.map digits := by
      rw [l]; simp [show kMsg ≠ kProgress by decide, show kTitle ≠ kProgress by decide,
        show kApp ≠ kProgress by decide, show kKind ≠ kProgress by decide,
        show kId ≠ kProgress by decide, show kState ≠ kProgress by decide]
    have l7 : lastValue kApp (toPairs (.set id c)) = c.app := by
      rw [l]; simp [show kMsg ≠ kApp by decide, show kTitle ≠ kApp by decide,
        show kProgress ≠ kApp by decide, show kKind ≠ kApp by decide,
        show kId ≠ kApp by decide, show kState ≠ kApp by decide]
    simp only [l1, l2, l3, l4, stateOf_stateName, Option.bind_some, Option.map_some]
    obtain ⟨st, kind, progress, app, title, msg⟩ := c
    simp only [content, l5, l6, l7, Option.some.injEq, Report.set.injEq, true_and,
      Content.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_⟩
    · cases kind with
      | none => simp
      | some k => simp [show st = .blocked from hkind (by simp), kindOf_kindName]
    · cases progress with
      | none => simp
      | some n =>
        obtain ⟨hn, ha⟩ := hprog n rfl
        have ha : st.active = true := ha
        simp [ha, (digits_spec n (Nat.lt_succ_of_le hn)).1]
    · cases app with
      | none => rfl
      | some a => simpa using happ a rfl

/-! ## Size -/

def wireLength (ps : List (Bytes × Bytes)) : Nat := (ps.map fun p => p.1.length + p.2.length + 2).sum

theorem length_body (ps : List (Bytes × Bytes)) : (body ps).length ≤ wireLength ps - 1 := by
  induction ps with
  | nil => simp [body]
  | cons p ps ih =>
    cases ps with
    | nil => simp [body, wireLength]; omega
    | cons q r =>
      simp only [body, List.length_append, List.length_cons, wireLength, List.map_cons,
        List.sum_cons] at ih ⊢
      omega

theorem wireLength_append (a b : List (Bytes × Bytes)) :
    wireLength (a ++ b) = wireLength a + wireLength b := by simp [wireLength]

theorem wireLength_opt {k : Bytes} {o : Option Bytes} {n : Nat} (h : ∀ v ∈ o, v.length ≤ n) :
    wireLength (opt k o) ≤ k.length + n + 2 := by
  cases o with
  | none => simp [opt, wireLength]
  | some v => have := h v rfl; simp [opt, wireLength]; omega

theorem wireLength_idPair {id : Path} (h : IsPath id) : wireLength (idPair id) ≤ 132 :=
  wireLength_opt (k := kId) (n := 128) fun v hv => by
    split at hv
    · cases hv
    · cases hv; exact h.2.2

/-- ENCODE-1: the longest report takes 3220 bytes, so the 4096 limit is never reached. The
specification says "The largest legal report is under 3300". -/
theorem encode_length {r : Report} {b : Bytes} (h : encode r = some b) : b.length ≤ 3220 := by
  unfold encode at h
  split at h
  · next hl =>
    cases h
    have hb := length_body (toPairs r)
    have : wireLength (toPairs r) ≤ 3212 := by
      cases r with
      | clear id =>
        have := wireLength_idPair hl
        simp only [toPairs, wireLength, List.map_cons, List.sum_cons] at this ⊢
        have h1 : kState.length = 5 := rfl
        have h2 : (key "clear").length = 5 := rfl
        simp only [h1, h2]; omega
      | set id c =>
        obtain ⟨hid, _, hprog, happ, htitle, hmsg⟩ := hl
        have a1 := wireLength_idPair hid
        have a2 := wireLength_opt (k := kKind) (o := c.kind.map kindName) (n := 10) (by
          intro v hv
          obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.1 hv
          cases k <;> decide)
        have a3 := wireLength_opt (k := kProgress) (o := c.progress.map digits) (n := 3) (by
          intro v hv
          obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hv
          exact (digits_spec n (Nat.lt_succ_of_le (hprog n hn).1)).2.2)
        have a4 := wireLength_opt (k := kApp) (o := c.app) (n := 32) fun v hv => (happ v hv).2.1
        have a5 := wireLength_opt (k := kTitle) (o := c.title.map encodeBase64) (n := 256) (by
          intro v hv
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hv
          have := (htitle t ht).2.1; rw [length_encodeBase64]; omega)
        have a6 := wireLength_opt (k := kMsg) (o := c.msg.map encodeBase64) (n := 2732) (by
          intro v hv
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hv
          have := (hmsg t ht).2.1; rw [length_encodeBase64]; omega)
        have a0 : (stateName c.state).length ≤ 7 := by cases c.state <;> decide
        have e : wireLength (toPairs (.set id c)) =
            kState.length + (stateName c.state).length + 2 + (wireLength (idPair id) +
              wireLength (opt kKind (c.kind.map kindName)) +
              wireLength (opt kProgress (c.progress.map digits)) + wireLength (opt kApp c.app) +
              wireLength (opt kTitle (c.title.map encodeBase64)) +
              wireLength (opt kMsg (c.msg.map encodeBase64))) := by
          simp only [toPairs, ← wireLength_append]; simp [wireLength]
        have k0 : kState.length = 5 := rfl
        have k2 : kKind.length = 4 := rfl
        have k3 : kProgress.length = 8 := rfl
        have k4 : kApp.length = 3 := rfl
        have k5 : kTitle.length = 5 := rfl
        have k6 : kMsg.length = 3 := rfl
        omega
    have i1 : introducer.length = 7 := rfl
    have i2 : terminator.length = 2 := rfl
    simp only [List.length_append]; omega
  · cases h

/-! ## Main theorems -/

/-- ENCODE-2: a terminal reads an encoded report back exactly as it was written. -/
theorem parse_encode {r : Report} {b : Bytes} (h : encode r = some b) :
    ∃ params, b = introducer ++ params ++ terminator ∧ parse params = some r := by
  have hlen := encode_length h
  unfold encode at h
  split at h
  · next hl =>
    cases h
    refine ⟨_, rfl, ?_⟩
    have i1 : introducer.length = 7 := rfl
    have i2 : terminator.length = 2 := rfl
    simp only [List.length_append] at hlen
    have hne : toPairs r ≠ [] := by cases r <;> simp [toPairs]
    rw [parse, pairs_body hne fun p hp => (good_toPairs hl p hp).1, parsePairs_toPairs hl]
    rw [ite_eq_left]; omega
  · cases h

theorem content_legal {params : Bytes} {id : Path} {c : Content}
    (h : parse params = some (.set id c)) : Content.Legal c := by
  obtain ⟨hk, hp, ha⟩ := parse_content h
  obtain ⟨ht, hm⟩ := parse_text h
  obtain ⟨_, _, ps, _, _, st, _, title, msg, _, _, _, et, em, hr⟩ := parse_eq_some h
  have ne {k : Bytes} {max : Nat} {t : Bytes} (he : textOf k max ps = some (some t)) : t ≠ [] := by
    rintro rfl
    unfold textOf at he
    split at he
    · cases he
    · cases he
    · next v hv _ =>
      obtain ⟨t', hd, hh⟩ := Option.map_eq_some_iff.1 he
      cases hh
      exact decodeText_ne_nil hv hd
  refine ⟨hk, fun n hn => ?_, ha, fun t h' => ⟨?_, ht t h'⟩, fun t h' => ⟨?_, hm t h'⟩⟩
  · obtain ⟨h1, h2⟩ := hp n hn
    exact ⟨h1, by rcases h2 with h2 | h2 <;> simp [h2, State.active]⟩
  · cases st with
    | none => cases hr
    | some st => cases hr; exact ne (by rw [et]; exact congrArg some h')
  · cases st with
    | none => cases hr
    | some st => cases hr; exact ne (by rw [em]; exact congrArg some h')

/-- ENCODE-3: every report a terminal can accept can be sent, so `encode` rejects nothing but
what a terminal would never produce. -/
theorem encode_of_parse {params : Bytes} {r : Report} (h : parse params = some r) :
    (encode r).isSome := by
  have hid : IsPath (Report.target r) := by
    rcases parse_target h with ⟨h, _⟩ | ⟨v, _, rfl, _, h1, h2, h3⟩
    · rw [h]; exact ⟨by simp, by simp, by simp [join]⟩
    · exact ⟨h1, h2, h3⟩
  have : Report.Legal r := by
    cases r with
    | clear id => exact hid
    | set id c => exact ⟨hid, content_legal h⟩
  simp [encode, this]

end Osc7501.Parse
