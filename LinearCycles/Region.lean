module

public import LinearCycles.LocalPayment

/-! A region is the set of points at bounded underlying distance from
some location. All propagation is along walks of the underlying graph. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {r : ℕ}

def Near (X : Digraph V) (r : ℕ) (P : Finset V) (v : V) :=
  ∃ a ∈ P, ReachWithin (undirected X) r a v

variable {P Q : Finset V} {u v : V} {s t : ℕ}

omit [Fintype V] in
theorem Near.of_mem (h : v ∈ P) : Near X r P v := ⟨v,h,.refl _ _⟩

omit [Fintype V] in
theorem Near.mono (h : Near X r P v) (hr : r ≤ s) : Near X s P v := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha,he.mono hr⟩

omit [Fintype V] in
theorem Near.chain (h : Near X r P u) (he : ReachWithin (undirected X) s u v)
    (ht : r+s ≤ t) : Near X t P v := by
  obtain ⟨a,ha,h'⟩ := h
  exact ⟨a,ha,(h'.trans he).mono ht⟩

omit [Fintype V] in
theorem Near.via (h : Near X r P v) (hp : ∀ a ∈ P, Near X s Q a)
    (ht : s+r ≤ t) : Near X t Q v := by
  obtain ⟨a,ha,h'⟩ := h
  exact (hp a ha).chain h' ht

omit [Fintype V] in
theorem walk_prop {Y : Digraph V} {a b : V} (h : ReachWithin Y r a b) (p : V → Prop)
    (ha : p a)
    (step : ∀ u v, ReachWithin Y r a v → Y u v → p u → p v) : p b := by
  obtain ⟨w,hw⟩ := h
  induction w with
  | nil => exact ha
  | cons w e ih =>
    have h' : w.length + 1 ≤ r := hw
    exact step _ _ ⟨.cons w e,hw⟩ e (ih (by omega))

def middle (z : ℝ) := 1/10 ≤ z ∧ z ≤ 9/10
def bit (P : Finset V) (v : V) : ℝ := if v ∈ P then 1 else 0

def Slow (X : Digraph V) (z : V → ℝ) :=
  ∀ u v, undirected X u v → |z u - z v| ≤ 1/100

omit [Fintype V] in
theorem propagate {z w : V → ℝ} (hz : Slow X z) (hw : Slow X w)
    (h : ReachWithin (undirected X) r u v)
    (start : |z u - w u| ≤ 1/2)
    (h₁ : ∀ a, 0 ≤ z a ∧ z a ≤ 1) (h₂ : ∀ a, 0 ≤ w a ∧ w a ≤ 1)
    (good : ∀ a, ReachWithin (undirected X) r u a →
      middle (z a) ∨ middle (w a) → |z a - w a| ≤ 1/2) :
    |z v - w v| ≤ 1/2 := by
  refine walk_prop h (fun a => |z a - w a| ≤ 1/2) start ?_
  intro a b hb he h'
  by_cases hm : middle (z b) ∨ middle (w b)
  · exact good b hb hm
  have h₃ := abs_le.mp (hz a b he)
  have h₄ := abs_le.mp (hw a b he)
  have h₅ := abs_le.mp h'
  have h₆ : z b < 1/10 ∨ 9/10 < z b := by
    unfold middle at hm; push Not at hm; exact or_iff_not_imp_left.mpr fun e => hm.1 (le_of_not_gt e)
  have h₇ : w b < 1/10 ∨ 9/10 < w b := by
    unfold middle at hm; push Not at hm; exact or_iff_not_imp_left.mpr fun e => hm.2 (le_of_not_gt e)
  rw [abs_le]
  rcases h₆ with h|h <;> rcases h₇ with hh|hh <;> constructor <;> linarith [h₁ b,h₂ b]

omit [Fintype V] in
theorem same_bit {z w : ℝ} (h : |z-w| ≤ 1/2) (hz : |bit P v-z| ≤ 1/20)
    (hw : |bit Q v-w| ≤ 1/20) : v ∈ P ↔ v ∈ Q := by
  unfold bit at hz hw
  rw [abs_le] at hz hw h
  constructor
  · intro hv
    by_contra hn
    rw [ite_eq_left hv] at hz
    rw [ite_eq_right hn] at hw
    linarith
  intro hv
  by_contra hn
  rw [ite_eq_left hv] at hw
  rw [ite_eq_right hn] at hz
  linarith

end LinearCycles.Region
end
