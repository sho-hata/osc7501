import Osc7501.Id

/-!
# Records of one terminal

Executable model of the record rules of the specification (revision 0.4), and
proofs that it obeys them. Entries are kept in the order of their last update.
-/

namespace Osc7501

inductive State where
  | idle | working | done | blocked | error
  deriving DecidableEq, Repr

/-- Dropped when the process exits or a new prompt starts. -/
def State.active : State → Bool
  | .working | .blocked => true
  | _ => false

inductive Kind where
  | permission | question | auth
  deriving DecidableEq, Repr

/-- What a record holds: exactly the keys of the last report for its id. -/
structure Content where
  state : State
  kind : Option Kind := none
  progress : Option Nat := none
  app : Option Bytes := none
  title : Option Bytes := none
  msg : Option Bytes := none
  deriving DecidableEq, Repr

inductive Report where
  | set (id : Path) (c : Content)
  | clear (id : Path)

structure Entry where
  id : Path
  content : Content
  /-- Time of the last update. -/
  updated : Nat

structure Store where
  cap : Nat
  clock : Nat := 0
  entries : List Entry := []

namespace Store

/-! ## Executable model -/

/-- "256; terminals MUST support at least 64". 0 selects the default. -/
def new (limit : Nat) : Store := { cap := max (if limit = 0 then 256 else limit) 64 }

def find (s : Store) (id : Path) : Option Content :=
  (s.entries.find? (·.id = id)).map (·.content)

def others (s : Store) (id : Path) : List Entry := s.entries.filter (·.id ≠ id)

/-- Whether a report for `id` would create a record past the cap. -/
def Overflows (s : Store) (id : Path) : Prop :=
  (∀ e ∈ s.entries, e.id ≠ id) ∧ s.cap ≤ s.entries.length

instance (s : Store) (id : Path) : Decidable (s.Overflows id) := by
  unfold Overflows; infer_instance

def apply (s : Store) : Report → Store
  | .clear id => { s with entries := s.entries.filter fun e => !id.isPrefixOf e.id }
  | .set id c =>
    let kept := if s.Overflows id then s.entries.tail else s.others id
    { s with clock := s.clock + 1, entries := kept ++ [⟨id, c, s.clock + 1⟩] }

def endActive (s : Store) : Store :=
  { s with entries := s.entries.filter fun e => !e.content.state.active }

def reset (s : Store) : Store := { s with entries := [] }

def ownApp (s : Store) (id : Path) : Option Bytes := (s.find id).bind (·.app)

/-- Looks for an app at depth `n` of `id`, then at each shallower depth. -/
def appFrom (s : Store) (id : Path) : Nat → Option Bytes
  | 0 => s.ownApp []
  | n + 1 => (s.ownApp (id.take (n + 1))).or (s.appFrom id n)

def app (s : Store) (id : Path) : Option Bytes := s.appFrom id id.length

/-! ## Invariant -/

structure WF (s : Store) : Prop where
  capPos : 64 ≤ s.cap
  bounded : s.entries.length ≤ s.cap
  /-- At most one record per id. -/
  unique : s.entries.Pairwise (·.id ≠ ·.id)
  ordered : s.entries.Pairwise (·.updated < ·.updated)
  past : ∀ e ∈ s.entries, e.updated ≤ s.clock

inductive Reachable : Store → Prop where
  | new (limit) : Reachable (new limit)
  | apply {s} (r) : Reachable s → Reachable (s.apply r)
  | endActive {s} : Reachable s → Reachable s.endActive
  | reset {s} : Reachable s → Reachable s.reset

theorem wf_new (limit : Nat) : (new limit).WF :=
  ⟨by simp only [new]; omega, by simp [new], by simp [new], by simp [new], by simp [new]⟩

theorem wf_filter {s : Store} (h : s.WF) (p : Entry → Bool) :
    ({ s with entries := s.entries.filter p } : Store).WF :=
  ⟨h.capPos, Nat.le_trans (List.length_filter_le _ _) h.bounded,
    h.unique.filter _, h.ordered.filter _, fun e he => h.past e (List.mem_filter.1 he).1⟩

theorem wf_set {s : Store} (h : s.WF) (id : Path) (c : Content) : (s.apply (.set id c)).WF := by
  have hcap := h.capPos
  have hb := h.bounded
  simp only [apply]
  split
  · next ho =>
    have hsub := List.tail_sublist s.entries
    refine ⟨hcap, ?_, ?_, ?_, ?_⟩
    · simp; omega
    · refine List.pairwise_append.2 ⟨h.unique.sublist hsub, by simp, ?_⟩
      intro a ha b hb; simp at hb; subst hb; exact ho.1 a (hsub.subset ha)
    · refine List.pairwise_append.2 ⟨h.ordered.sublist hsub, by simp, ?_⟩
      intro a ha b hb; simp at hb; subst hb
      exact Nat.lt_succ_of_le (h.past a (hsub.subset ha))
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact Nat.le_succ_of_le (h.past e (hsub.subset he))
      · simp at he; subst he; exact Nat.le_refl _
  · next ho =>
    have hmem : ∀ {a}, a ∈ s.others id → a ∈ s.entries ∧ a.id ≠ id := by
      intro a ha; simpa [others] using ha
    refine ⟨hcap, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      by_cases hn : ∀ e ∈ s.entries, e.id ≠ id
      · have : ¬ s.cap ≤ s.entries.length := fun hl => ho ⟨hn, hl⟩
        have := List.length_filter_le (fun e : Entry => decide (e.id ≠ id)) s.entries
        simp only [others]; omega
      · have : (s.others id).length < s.entries.length := by
          refine Nat.lt_of_le_of_ne (List.length_filter_le _ _) fun heq => hn fun e he => ?_
          have := List.length_filter_eq_length_iff.1 heq e he
          simpa using this
        omega
    · refine List.pairwise_append.2 ⟨h.unique.filter _, by simp, ?_⟩
      intro a ha b hb; simp at hb; subst hb; exact (hmem ha).2
    · refine List.pairwise_append.2 ⟨h.ordered.filter _, by simp, ?_⟩
      intro a ha b hb; simp at hb; subst hb
      exact Nat.lt_succ_of_le (h.past a (hmem ha).1)
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact Nat.le_succ_of_le (h.past e (hmem he).1)
      · simp at he; subst he; exact Nat.le_refl _

theorem Reachable.wf {s : Store} (h : Reachable s) : s.WF := by
  induction h with
  | new limit => exact wf_new limit
  | apply r _ ih =>
    cases r with
    | set id c => exact wf_set ih id c
    | clear id => exact wf_filter ih _
  | endActive _ ih => exact wf_filter ih _
  | reset _ ih => exact ⟨ih.capPos, Nat.zero_le _, .nil, .nil, fun _ he => nomatch he⟩

/-! ## The rules of the specification -/

/-- STORE-1: the cap always holds, and is at least 64. -/
theorem length_le_cap {s : Store} (h : Reachable s) :
    s.entries.length ≤ s.cap ∧ 64 ≤ s.cap := ⟨h.wf.bounded, h.wf.capPos⟩

/-- STORE-2: "Each report replaces its record completely." -/
theorem find_set_self (s : Store) (id : Path) (c : Content) :
    (s.apply (.set id c)).find id = some c := by
  have hk : ∀ e ∈ (if s.Overflows id then s.entries.tail else s.others id), e.id ≠ id := by
    intro e he
    split at he
    · next ho => exact ho.1 e (List.mem_of_mem_tail he)
    · simpa using (List.mem_filter.1 he).2
  have hn : (if s.Overflows id then s.entries.tail else s.others id).find? (·.id = id) = none := by
    rw [List.find?_eq_none]; intro e he; simpa using hk e he
  simp [find, apply, List.find?_append, hn]

/-- STORE-3: without overflow, a report leaves every other record alone. -/
theorem mem_set_of_not_overflows {s : Store} {id : Path} (ho : ¬ s.Overflows id) (c : Content)
    {e : Entry} (hne : e.id ≠ id) :
    e ∈ (s.apply (.set id c)).entries ↔ e ∈ s.entries := by
  simp only [apply, ite_eq_right ho, List.mem_append, List.mem_singleton, others, List.mem_filter]
  constructor
  · rintro (h | rfl)
    · exact h.1
    · exact absurd rfl hne
  · exact fun h => .inl ⟨h, by simpa using hne⟩

/-- STORE-4: on overflow exactly one record goes, the one updated least recently. -/
theorem overflow_evicts_oldest {s : Store} (h : Reachable s) {id : Path} (ho : s.Overflows id)
    (c : Content) :
    ∃ old ∈ s.entries, (∀ e ∈ s.entries, e ≠ old → old.updated < e.updated) ∧
      ∀ e, e.id ≠ id → (e ∈ (s.apply (.set id c)).entries ↔ e ∈ s.entries ∧ e ≠ old) := by
  have hw := h.wf
  have hc := hw.capPos
  have hl := ho.2
  cases hs : s.entries with
  | nil => simp [hs] at hl; omega
  | cons old rest =>
    have hord := hw.ordered
    rw [hs, List.pairwise_cons] at hord
    refine ⟨old, by simp, ?_, ?_⟩
    · intro e he hne
      rcases List.mem_cons.1 he with rfl | he
      · exact absurd rfl hne
      · exact hord.1 e he
    · intro e hne
      simp only [apply, ite_eq_left ho, hs, List.tail_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      constructor
      · rintro (he | rfl)
        · exact ⟨.inr he, fun heq => Nat.lt_irrefl _ (heq ▸ hord.1 e he)⟩
        · exact absurd rfl hne
      · rintro ⟨rfl | he, hn⟩
        · exact absurd rfl hn
        · exact .inl he

/-- STORE-5: `clear` removes the addressed record and every record beneath it, nothing else. -/
theorem mem_clear (s : Store) (id : Path) (e : Entry) :
    e ∈ (s.apply (.clear id)).entries ↔ e ∈ s.entries ∧ ¬ id <+: e.id := by
  simp [apply, ← List.isPrefixOf_iff_prefix]

/-- STORE-6: `clear` without an id removes every record. -/
theorem clear_root (s : Store) : (s.apply (.clear [])).entries = [] := by
  simp [apply]

/-- STORE-7: process exit and a new prompt drop `working` and `blocked`, nothing else. -/
theorem mem_endActive (s : Store) (e : Entry) :
    e ∈ s.endActive.entries ↔
      e ∈ s.entries ∧ e.content.state ≠ .working ∧ e.content.state ≠ .blocked := by
  simp only [endActive, List.mem_filter]
  cases e.content.state <;> simp [State.active]

/-- STORE-8: a full reset removes every record. -/
theorem reset_entries (s : Store) : s.reset.entries = [] := rfl

theorem appFrom_eq_some (s : Store) (id : Path) (n : Nat) (a : Bytes) :
    s.appFrom id n = some a ↔
      ∃ k ≤ n, s.ownApp (id.take k) = some a ∧
        ∀ j, k < j → j ≤ n → s.ownApp (id.take j) = none := by
  induction n with
  | zero =>
    simp only [appFrom]
    constructor
    · exact fun h => ⟨0, Nat.le_refl _, by simpa using h, fun j _ _ => by omega⟩
    · rintro ⟨k, hk, h, _⟩
      obtain rfl : k = 0 := by omega
      simpa using h
  | succ n ih =>
    simp only [appFrom]
    cases ho : s.ownApp (id.take (n + 1)) with
    | some b =>
      simp only [Option.some_or]
      constructor
      · exact fun h => ⟨n + 1, Nat.le_refl _, by rw [ho, h], fun j _ _ => by omega⟩
      · rintro ⟨k, hk, h, hn⟩
        by_cases hkn : k = n + 1
        · rw [← h, hkn, ho]
        · have := hn (n + 1) (by omega) (Nat.le_refl _)
          rw [ho] at this; cases this
    | none =>
      simp only [Option.none_or, ih]
      constructor
      · rintro ⟨k, hk, h, hn⟩
        refine ⟨k, by omega, h, fun j h1 h2 => ?_⟩
        by_cases hj : j = n + 1
        · rw [hj, ho]
        · exact hn j h1 (by omega)
      · rintro ⟨k, hk, h, hn⟩
        by_cases hkn : k = n + 1
        · rw [hkn, ho] at h; cases h
        · exact ⟨k, by omega, h, fun j h1 h2 => hn j h1 (by omega)⟩

/-- STORE-9: a record's app is its own, or that of its nearest ancestor that has one. -/
theorem app_eq_some_iff (s : Store) (id : Path) (a : Bytes) :
    s.app id = some a ↔
      ∃ anc, anc <+: id ∧ s.ownApp anc = some a ∧
        ∀ q, q <+: id → anc.length < q.length → s.ownApp q = none := by
  rw [app, appFrom_eq_some]
  constructor
  · rintro ⟨k, hk, h, hn⟩
    refine ⟨id.take k, List.take_prefix _ _, h, fun q hq hl => ?_⟩
    have := hn q.length (by simp only [List.length_take] at hl; omega) hq.length_le
    rwa [← List.prefix_iff_eq_take.1 hq] at this
  · rintro ⟨anc, hp, h, hn⟩
    refine ⟨anc.length, hp.length_le, ?_, fun j h1 h2 => ?_⟩
    · rwa [← List.prefix_iff_eq_take.1 hp]
    · exact hn _ (List.take_prefix _ _) (by simp only [List.length_take]; omega)

end Store
end Osc7501
