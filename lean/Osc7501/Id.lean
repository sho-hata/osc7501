/-!
# Record ids

Specification (revision 0.4), "Records and ids" and "Limits":

    id := segment ("/" segment)*      segment := [A-Za-z0-9_.+-]{1,32}

at most 128 bytes in total and 8 levels deep. No id addresses the root record.
`/` makes a parent and a child.
-/

namespace Osc7501

abbrev Bytes := List UInt8

/-- An id as its segments. `[]` is the root record. -/
abbrev Path := List Bytes

def slash : UInt8 := 0x2f

/-! ## Specification -/

/-- `[A-Za-z0-9_.+-]` -/
def IsSegmentByte (c : UInt8) : Prop :=
  (0x41 ≤ c ∧ c ≤ 0x5a) ∨ (0x61 ≤ c ∧ c ≤ 0x7a) ∨ (0x30 ≤ c ∧ c ≤ 0x39) ∨
    c = 0x5f ∨ c = 0x2e ∨ c = 0x2b ∨ c = 0x2d

instance (c : UInt8) : Decidable (IsSegmentByte c) := by
  unfold IsSegmentByte; infer_instance

def IsSegment (s : Bytes) : Prop :=
  1 ≤ s.length ∧ s.length ≤ 32 ∧ ∀ c ∈ s, IsSegmentByte c

instance (s : Bytes) : Decidable (IsSegment s) := by
  unfold IsSegment; infer_instance

/-- The wire form of a path. -/
def join : Path → Bytes
  | [] => []
  | [s] => s
  | s :: t :: r => s ++ slash :: join (t :: r)

/-- `s` is the wire form of the non-root path `p`, within every limit. -/
def IsId (s : Bytes) (p : Path) : Prop :=
  s = join p ∧ p ≠ [] ∧ (∀ seg ∈ p, IsSegment seg) ∧ p.length ≤ 8 ∧ s.length ≤ 128

/-! ## Executable model -/

def splitSlash : Bytes → Path
  | [] => [[]]
  | c :: cs =>
    if c = slash then [] :: splitSlash cs
    else match splitSlash cs with
      | [] => [[c]]
      | s :: ss => (c :: s) :: ss

/-- Parses a non-root id. -/
def parseId (s : Bytes) : Option Path :=
  let p := splitSlash s
  if (∀ seg ∈ p, IsSegment seg) ∧ p.length ≤ 8 ∧ s.length ≤ 128 then some p else none

/-- Containment on the wire form: the same id, or a prefix followed by `/`. -/
def containsBytes (a b : Bytes) : Bool :=
  a == [] || a == b || (a ++ [slash]).isPrefixOf b

/-! ## Proofs -/

theorem splitSlash_ne_nil (s : Bytes) : splitSlash s ≠ [] := by
  cases s with
  | nil => simp [splitSlash]
  | cons c cs =>
    simp only [splitSlash]
    split
    · simp
    · split <;> simp

theorem join_cons (s : Bytes) {p : Path} (h : p ≠ []) :
    join (s :: p) = s ++ slash :: join p := by
  cases p with
  | nil => exact absurd rfl h
  | cons => rfl

theorem join_splitSlash (s : Bytes) : join (splitSlash s) = s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    simp only [splitSlash]
    split
    · next h => rw [join_cons _ (splitSlash_ne_nil cs), ih, h]; rfl
    · split
      · next h => exact absurd h (splitSlash_ne_nil cs)
      · next t ts h =>
        rw [h] at ih
        cases ts with
        | nil => simpa [join] using ih
        | cons => simpa [join] using ih

theorem splitSlash_append (x t : Bytes) :
    splitSlash (x ++ slash :: t) = splitSlash x ++ splitSlash t := by
  induction x with
  | nil => simp [splitSlash]
  | cons c cs ih =>
    simp only [List.cons_append, splitSlash]
    split
    · simp [ih]
    · rw [ih]
      cases h : splitSlash cs with
      | nil => exact absurd h (splitSlash_ne_nil cs)
      | cons => simp

theorem splitSlash_segment {s : Bytes} (h : slash ∉ s) : splitSlash s = [s] := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    simp [splitSlash, ih h.2, Ne.symm h.1]

theorem splitSlash_join {p : Path} (hne : p ≠ []) (h : ∀ seg ∈ p, slash ∉ seg) :
    splitSlash (join p) = p := by
  induction p with
  | nil => exact absurd rfl hne
  | cons s r ih =>
    cases r with
    | nil => exact splitSlash_segment (h s (by simp))
    | cons t r =>
      rw [join_cons _ (by simp), splitSlash_append, splitSlash_segment (h s (by simp)),
        ih (by simp) (fun seg hs => h seg (List.mem_cons_of_mem _ hs))]
      rfl

theorem IsSegment.slash_not_mem {s : Bytes} (h : IsSegment s) : slash ∉ s :=
  fun hm => absurd (h.2.2 _ hm) (by decide)

theorem join_append {a c : Path} (ha : a ≠ []) (hc : c ≠ []) :
    join (a ++ c) = join a ++ slash :: join c := by
  induction a with
  | nil => exact absurd rfl ha
  | cons s r ih =>
    cases r with
    | nil => simpa [join] using join_cons s hc
    | cons t r =>
      rw [List.cons_append, join_cons _ (by simp), ih (by simp), join_cons s (by simp)]
      simp

theorem join_eq_nil {p : Path} (h : ∀ seg ∈ p, IsSegment seg) (hj : join p = []) : p = [] := by
  cases p with
  | nil => rfl
  | cons s r =>
    have hs := (h s (by simp)).1
    cases r <;> simp_all [join]

/-- ID-1: the model accepts exactly the ids of the grammar, and reads the right path. -/
theorem parseId_eq_some_iff (s : Bytes) (p : Path) : parseId s = some p ↔ IsId s p := by
  unfold parseId IsId
  constructor
  · intro h
    simp only at h
    split at h
    · next hc =>
      cases h
      exact ⟨(join_splitSlash s).symm, splitSlash_ne_nil s, hc.1, hc.2.1, hc.2.2⟩
    · cases h
  · rintro ⟨rfl, hne, hseg, hd, hl⟩
    have hs := splitSlash_join hne (fun seg h => (hseg seg h).slash_not_mem)
    simp only [hs]
    rw [ite_eq_left ⟨hseg, hd, hl⟩]

/-- ID-2: on valid ids, containment on the wire form is "itself or a descendant". -/
theorem containsBytes_iff {a b : Path} (ha : ∀ seg ∈ a, IsSegment seg)
    (hb : ∀ seg ∈ b, IsSegment seg) :
    containsBytes (join a) (join b) = true ↔ a <+: b := by
  have nsa := fun seg h => (ha seg h).slash_not_mem
  have nsb := fun seg h => (hb seg h).slash_not_mem
  simp only [containsBytes, Bool.or_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ((h | h) | ⟨t, h⟩)
    · rw [join_eq_nil ha h]; exact List.nil_prefix
    · by_cases hne : a = []
      · rw [hne]; exact List.nil_prefix
      · have hbne : b ≠ [] := fun hb0 => hne (join_eq_nil ha (by rw [h, hb0]; rfl))
        have := congrArg splitSlash h
        rw [splitSlash_join hne nsa, splitSlash_join hbne nsb] at this
        rw [this]; exact List.prefix_refl _
    · by_cases hne : a = []
      · rw [hne]; exact List.nil_prefix
      · have h' : join a ++ slash :: t = join b := by simpa using h
        have hbne : b ≠ [] := by rintro rfl; simp [join] at h'
        have := congrArg splitSlash h'
        rw [splitSlash_append, splitSlash_join hne nsa, splitSlash_join hbne nsb] at this
        exact ⟨_, this⟩
  · rintro ⟨c, rfl⟩
    by_cases hne : a = []
    · simp [hne, join]
    by_cases hc : c = []
    · simp [hc]
    · right; exact ⟨join c, by rw [join_append hne hc]; simp⟩

end Osc7501
