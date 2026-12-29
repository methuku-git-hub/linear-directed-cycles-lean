module

public import LinearCycles.StampBounds

/-! The turn weights count a marked site once per constituent that marks it. This majorizes the union indicator while retaining the original middle-site charges for every occurrence. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)

def partPrices : s.TurnPrices where
  fee z := z.price D₂
  fixed := Constituent.stamps
  nn z := z.price_nn D₂
  covers z := z.price_cover D₂
  total z := z.price_total a.sites h
  invariant z := z.price_origin D₂

def turnCosts : s.Costs where
  F := (partPrices a h).payment
  H := (partPrices a h).fixedSet
  nn := (partPrices a h).positive
  covers := (partPrices a h).pays
  size z := ((partPrices a h).fixed_card z).trans h.marks
  total z := ((partPrices a h).total_payment z).trans h.turn
  mean v := ((partPrices a h).mean_payment v).trans
    ((mul_le_mul_of_nonneg_right (by norm_num : (12:ℝ) ≤ 18)
      (by unfold partCap; positivity)).trans h.turn)

variable (z : s.turn.Ω) (v : V)

theorem fixed_iff :
    v ∈ (turnCosts a h).H z ↔ ∃ y ∈ s.turn.parts z, v ∈ y.stamps :=
  (partPrices a h).mem_fixed v z

theorem middle_paid :
    (∑ i : s.Index z, (s.atIndex z i).sites.charge s.size D₂ v) ≤ (turnCosts a h).F z v := by
  rw [s.cost_eq (fun b => b.sites.charge s.size D₂ v) z]
  change _ ≤ s.turn.cost (fun y => y.price D₂ v) z
  rw [← Itinerary.entry_sum,← Itinerary.entry_sum]
  refine sum_le_sum fun i _ => ?_
  change _ ≤ ((s.turn.parts z).get i).price D₂ v
  rw [Constituent.price]
  exact le_add_of_nonneg_left (by split <;> norm_num)

end Selection

end LinearCycles.Pieces
end
