import Osc7501.Bytes

/-!
# `title` and `msg`

Specification (revision 0.4): the value is standard base64 of UTF-8 text, with
optional padding. The decoded text must not contain control characters, and is
at most 192 bytes for `title` and 2048 for `msg`.

UTF-8 is the one of Lean's own `String`: a string is a list of Unicode scalar
values together with the proof that its bytes encode them.

Choices where the specification is silent:

- text that is not valid UTF-8 discards the report
- padding is either complete or absent: `QQ=` does not decode
- the bits left over in the last character may be anything: `QR` decodes as `QQ`
-/

namespace Osc7501

/-! ## Specification -/

/-- `U+0000`–`U+001F`, `U+007F` and `U+0080`–`U+009F`. -/
def IsControl (c : Char) : Prop := c.toNat ≤ 0x1f ∨ (0x7f ≤ c.toNat ∧ c.toNat ≤ 0x9f)
instance (c : Char) : Decidable (IsControl c) := by unfold IsControl; infer_instance

/-- `t` is the UTF-8 of a text without control characters, in at most `max` bytes. -/
def IsText (max : Nat) (t : Bytes) : Prop :=
  t.length ≤ max ∧ ∃ s : String, s.toUTF8 = ⟨t.toArray⟩ ∧ ∀ c ∈ s.toList, ¬ IsControl c

/-! ## Executable model -/

/-- The value of a character of the standard alphabet. -/
def sextet (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 0x41 ≤ n ∧ n ≤ 0x5a then some (n - 0x41)
  else if 0x61 ≤ n ∧ n ≤ 0x7a then some (n - 0x61 + 26)
  else if 0x30 ≤ n ∧ n ≤ 0x39 then some (n - 0x30 + 52)
  else if n = 0x2b then some 62
  else if n = 0x2f then some 63
  else none

/-- Removes complete padding: one or two `=` that fill the last group of four. -/
def unpad (v : Bytes) : Bytes :=
  if v.length % 4 = 0 then
    match v.reverse with
    | 0x3d :: 0x3d :: r => r.reverse
    | 0x3d :: r => r.reverse
    | _ => v
  else v

def joinSextets : List Nat → Option Bytes
  | [] => some []
  | [_] => none
  | [a, b] => some [(a * 4 + b / 16).toUInt8]
  | [a, b, c] => some [(a * 4 + b / 16).toUInt8, (b % 16 * 16 + c / 4).toUInt8]
  | a :: b :: c :: d :: r => do
    return (a * 4 + b / 16).toUInt8 :: (b % 16 * 16 + c / 4).toUInt8 ::
      (c % 4 * 64 + d).toUInt8 :: (← joinSextets r)

def decodeBase64 (v : Bytes) : Option Bytes := do joinSextets (← (unpad v).mapM sextet)

def checkText (max : Nat) (t : Bytes) : Bool :=
  t.length ≤ max && match String.fromUTF8? ⟨t.toArray⟩ with
    | none => false
    | some s => s.toList.all fun c => !decide (IsControl c)

def decodeText (max : Nat) (v : Bytes) : Option Bytes :=
  (decodeBase64 v).filter (checkText max)

/-! ## Proofs -/

/-- TEXT-1: the check accepts exactly the texts of the specification. -/
theorem checkText_iff (max : Nat) (t : Bytes) : checkText max t = true ↔ IsText max t := by
  simp only [checkText, IsText, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    split at h
    · cases h
    · next s hs =>
      refine ⟨s, ?_, by simpa using h⟩
      unfold String.fromUTF8? at hs
      split at hs
      · cases hs; rfl
      · cases hs
  · rintro ⟨s, hs, hc⟩
    have hv : (⟨t.toArray⟩ : ByteArray).IsValidUTF8 := hs ▸ s.isValidUTF8
    have : String.fromUTF8? ⟨t.toArray⟩ = some s := by
      unfold String.fromUTF8?
      rw [dite_eq_left hv]
      congr 1
      exact String.toByteArray_inj.1 hs.symm
    rw [this]
    simpa using hc

theorem decodeText_isText {max : Nat} {v t : Bytes} (h : decodeText max v = some t) :
    IsText max t :=
  (checkText_iff max t).1 (Option.filter_eq_some_iff.1 h).2

/-- Only the empty value decodes to the empty text. -/
theorem decodeText_ne_nil {max : Nat} {v : Bytes} (hv : v ≠ []) : decodeText max v ≠ some [] := by
  intro h
  have hd := (Option.filter_eq_some_iff.1 h).1
  simp only [decodeBase64, Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
  obtain ⟨l, hl, hj⟩ := hd
  have hl0 : l = [] := by
    unfold joinSextets at hj
    split at hj <;> simp_all [Option.bind_eq_some_iff]
  subst hl0
  have hu : unpad v = [] := by
    cases hu : unpad v with
    | nil => rfl
    | cons c r => rw [hu] at hl; simp [List.mapM_cons, Option.bind_eq_some_iff] at hl
  unfold unpad at hu
  split at hu
  · next hm =>
    split at hu
    · next r hr =>
      have := congrArg List.length hr
      simp at hu; subst hu; simp at this; omega
    · next r _ hr =>
      have := congrArg List.length hr
      simp at hu; subst hu; simp at this; omega
    · exact hv hu
  · exact hv hu

/-! RFC 4648, section 10, with and without padding, and the choices above. -/

private def b (s : String) : Bytes := s.toList.map (·.toNat.toUInt8)

example : decodeBase64 (b "") = some (b "") := by decide
example : decodeBase64 (b "Zg==") = some (b "f") := by decide
example : decodeBase64 (b "Zm8=") = some (b "fo") := by decide
example : decodeBase64 (b "Zm9v") = some (b "foo") := by decide
example : decodeBase64 (b "Zm9vYg==") = some (b "foob") := by decide
example : decodeBase64 (b "Zm9vYmE=") = some (b "fooba") := by decide
example : decodeBase64 (b "Zm9vYmFy") = some (b "foobar") := by decide
example : decodeBase64 (b "Zg") = some (b "f") := by decide
example : decodeBase64 (b "Zm8") = some (b "fo") := by decide
example : decodeBase64 (b "Zh") = some (b "f") := by decide
example : decodeBase64 (b "Zg=") = none := by decide
example : decodeBase64 (b "Z") = none := by decide
example : decodeBase64 (b "Z===") = none := by decide
example : decodeBase64 (b "Zg==Zg==") = none := by decide
example : decodeBase64 (b "Zm-_") = none := by decide

end Osc7501
