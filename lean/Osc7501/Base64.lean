import Osc7501.Id
import Osc7501.Text

/-!
# Base64 encoding

The encoder of RFC 4648 with complete padding, and the proof that
`decodeBase64` inverts it.
-/

namespace Osc7501

/-- The six-bit groups of `t`, the last one filled with zero bits. -/
def toSextets : Bytes → List Nat
  | [] => []
  | [a] => [a.toNat / 4, a.toNat % 4 * 16]
  | [a, b] => [a.toNat / 4, a.toNat % 4 * 16 + b.toNat / 16, b.toNat % 16 * 4]
  | a :: b :: c :: r =>
    a.toNat / 4 :: (a.toNat % 4 * 16 + b.toNat / 16) :: (b.toNat % 16 * 4 + c.toNat / 64) ::
      c.toNat % 64 :: toSextets r

/-- The character of the standard alphabet for a six-bit value. -/
def sextetChar (n : Nat) : UInt8 :=
  (if n < 26 then n + 0x41 else if n < 52 then n - 26 + 0x61 else if n < 62 then n - 52 + 0x30
    else if n = 62 then 0x2b else 0x2f).toUInt8

def padding (t : Bytes) : Bytes :=
  if t.length % 3 = 1 then [0x3d, 0x3d] else if t.length % 3 = 2 then [0x3d] else []

def encodeBase64 (t : Bytes) : Bytes := (toSextets t).map sextetChar ++ padding t

/-! ## Proofs -/

theorem toSextets_lt (t : Bytes) : ∀ n ∈ toSextets t, n < 64 := by
  fun_induction toSextets t with
  | case1 => simp
  | case2 a => have := a.toNat_lt; simp; omega
  | case3 a b => have := a.toNat_lt; have := b.toNat_lt; simp; omega
  | case4 a b c r ih =>
    have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt
    simp only [List.mem_cons]
    rintro n (rfl | rfl | rfl | rfl | h)
    · omega
    · omega
    · omega
    · omega
    · exact ih n h

theorem toUInt8_eq {n : Nat} {a : UInt8} (h : n % 256 = a.toNat) : n.toUInt8 = a := by
  apply UInt8.toNat_inj.1
  simpa using h

theorem joinSextets_toSextets (t : Bytes) : joinSextets (toSextets t) = some t := by
  fun_induction toSextets t with
  | case1 => rfl
  | case2 a =>
    have := a.toNat_lt
    simp only [joinSextets, Option.some.injEq, List.cons.injEq, and_true]
    exact toUInt8_eq (by omega)
  | case3 a b =>
    have := a.toNat_lt; have := b.toNat_lt
    simp only [joinSextets, Option.some.injEq, List.cons.injEq, and_true]
    exact ⟨toUInt8_eq (by omega), toUInt8_eq (by omega)⟩
  | case4 a b c r ih =>
    have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt
    simp only [joinSextets, ih, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      Option.some.injEq, List.cons.injEq, and_true]
    exact ⟨toUInt8_eq (by omega), toUInt8_eq (by omega), toUInt8_eq (by omega)⟩

theorem sextetChar_spec : ∀ n < 64, sextet (sextetChar n) = some n ∧ sextetChar n ≠ 0x3d ∧
    (IsSegmentByte (sextetChar n) ∨ sextetChar n = 0x2f) := by decide

theorem length_toSextets (t : Bytes) :
    (toSextets t).length = 4 * (t.length / 3) +
      (if t.length % 3 = 1 then 2 else if t.length % 3 = 2 then 3 else 0) := by
  fun_induction toSextets t with
  | case1 => rfl
  | case2 => simp
  | case3 => simp
  | case4 a b c r ih =>
    simp only [List.length_cons, ih]
    have h1 : (r.length + 1 + 1 + 1) / 3 = r.length / 3 + 1 := by omega
    have h2 : (r.length + 1 + 1 + 1) % 3 = r.length % 3 := by omega
    simp only [h1, h2]; omega

theorem length_encodeBase64 (t : Bytes) : (encodeBase64 t).length = 4 * ((t.length + 2) / 3) := by
  simp only [encodeBase64, padding, List.length_append, List.length_map, length_toSextets]
  split
  · simp; omega
  · split
    · simp; omega
    · simp; omega

theorem unpad_append {s : Bytes} {p : Bytes} (hs : ∀ c ∈ s, c ≠ 0x3d)
    (hp : p = [0x3d, 0x3d] ∨ p = [0x3d] ∨ p = []) (hl : (s ++ p).length % 4 = 0) :
    unpad (s ++ p) = s := by
  have hr : ∀ c ∈ s.reverse, c ≠ 0x3d := by simpa using hs
  simp only [unpad, hl, ite_true, List.reverse_append]
  rcases hp with rfl | rfl | rfl
  · simp
  · cases h : s.reverse with
    | nil => simpa using h.symm
    | cons c r =>
      have hc : c ≠ 0x3d := hr c (by simp [h])
      have : (c :: r).reverse = s := by rw [← h]; simp
      simp only [List.reverse_singleton, List.singleton_append]
      split
      · next heq => simp at heq; exact absurd heq.1 hc
      · next heq => simp at heq; rw [← heq, this]
      · next h1 => exact absurd rfl (h1 _)
  · simp only [List.reverse_nil, List.nil_append, List.append_nil]
    split
    · next heq => exact absurd rfl (hr 0x3d (by simp [heq]))
    · next heq => exact absurd rfl (hr 0x3d (by simp [heq]))
    · rfl

theorem mapM_sextet {l : List Nat} (h : ∀ n ∈ l, n < 64) :
    (l.map sextetChar).mapM sextet = some l := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp [(sextetChar_spec n (h n (by simp))).1, ih fun m hm => h m (by simp [hm])]

/-- BASE64-1: decoding inverts encoding. -/
theorem decode_encodeBase64 (t : Bytes) : decodeBase64 (encodeBase64 t) = some t := by
  have hu : unpad (encodeBase64 t) = (toSextets t).map sextetChar := by
    refine unpad_append ?_ ?_ ?_
    · intro c hc
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc
      exact (sextetChar_spec n (toSextets_lt t n hn)).2.1
    · unfold padding; split
      · simp
      · split <;> simp
    · have := length_encodeBase64 t
      unfold encodeBase64 at this; omega
  simp [decodeBase64, hu, mapM_sextet (toSextets_lt t), joinSextets_toSextets]

theorem mem_encodeBase64 {t : Bytes} {c : UInt8} (h : c ∈ encodeBase64 t) :
    IsSegmentByte c ∨ c = 0x2f ∨ c = 0x3d := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
    rcases (sextetChar_spec n (toSextets_lt t n hn)).2.2 with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · unfold padding at h
    split at h
    · simp at h; exact .inr (.inr h)
    · split at h
      · simp at h; exact .inr (.inr h)
      · simp at h

end Osc7501
