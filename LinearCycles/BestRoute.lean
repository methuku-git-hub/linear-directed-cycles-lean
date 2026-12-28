module

public import LinearCycles.Convolution

/-! Exponentiated negative length of a shortest path. Zero weights give
zero even for a disconnected pair. A supremum over all walks avoids a
choice of paths as the underlying transition probabilities vary. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Geometry
open DirectedCycles Finset Real
open scoped Classical

variable {V : Type} {X : Digraph V} {K L : Kernel V} {x y z : V} {p q : ℝ}

inductive Route (K : Kernel V) : V → V → ℝ → Prop
  | nil (x : V) : Route K x x 1
  | step {x y z : V} {p : ℝ} (h : Route K y z p) : Route K x z (K x y * p)

def best (K : Kernel V) (x y : V) := sSup {p | Route K x y p}

structure Light (K : Kernel V) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  small : ∀ x y, K x y ≤ 1/2

theorem Route.arc (K : Kernel V) (x y : V) : Route K x y (K x y) := by
  simpa only [mul_one] using (step (x := x) (nil (K := K) y))

theorem Route.interval (h : Route K x y p) (hk : Light K) : 0 ≤ p ∧ p ≤ 1 := by
  induction h with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | @step x y z p _ ih => exact ⟨mul_nonneg (hk.nonneg _ _) ih.1,
      (mul_le_of_le_one_right (hk.nonneg x y) ih.2).trans ((hk.small x y).trans (by norm_num))⟩

theorem best_le (h : ∀ p, Route K x y p → p ≤ q) : best K x y ≤ q :=
  csSup_le ⟨K x y, Route.arc K x y⟩ h

theorem Route.bound (h : Route K x y p) (hk : Light K) : p ≤ best K x y :=
  le_csSup ⟨1,fun _ g => (Route.interval g hk).2⟩ h

variable (hk : Light K)
include hk

theorem Light.edge (x y : V) : K x y ≤ best K x y := (Route.arc K x y).bound hk

theorem Light.positive (x y : V) : 0 ≤ best K x y := (hk.nonneg x y).trans (hk.edge x y)

theorem Light.one (x y : V) : best K x y ≤ 1 :=
  best_le fun _ h => (h.interval hk).2

theorem Light.self (x : V) : best K x x = 1 :=
  le_antisymm (hk.one _ _) ((Route.nil _).bound hk)

theorem Light.first (x y z : V) : K x y * best K y z ≤ best K x z := by
  rcases (hk.nonneg x y).eq_or_lt with h|h
  · rw [← h,zero_mul]; exact hk.positive _ _
  rw [mul_comm,← le_div_iff₀ h]
  apply best_le
  intro p hp
  rw [le_div_iff₀ h,mul_comm]
  exact (hp.step (x := x)).bound hk

theorem Light.triangle (x y z : V) : best K x y * best K y z ≤ best K x z := by
  rcases (hk.positive y z).eq_or_lt with h|h
  · rw [← h,mul_zero]; exact hk.positive _ _
  rw [← le_div_iff₀ h]
  apply best_le
  intro p hp
  rw [le_div_iff₀ h]
  clear h
  induction hp with
  | nil => rw [one_mul]
  | @step a b c p _ ih =>
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (hk.nonneg a b)).trans (hk.first a b z)

theorem Light.off (h : x ≠ y) : best K x y ≤ 1/2 := by
  apply best_le
  intro p hp
  cases hp with
  | nil => exact (h rfl).elim
  | @step _ b _ _ g =>
    exact (mul_le_of_le_one_right (hk.nonneg x b) (g.interval hk).2).trans (hk.small x b)

end LinearCycles.Geometry
end
