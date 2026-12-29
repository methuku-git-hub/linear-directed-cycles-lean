module

public import LinearCycles.BipartiteCut

/-! Estimate the new minimum by evaluating the old cut. Two signed changes to the direct prices need only be summed on the retained rows. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

namespace Capacity
variable {R C : Type} [Fintype R] [Fintype C] {D E : Capacity R C} {k : Cut R C}
    {r : R} {c : C}

theorem cost_change (k : Cut R C) {g u : R → ℝ}
    (hr : ∀ r, E.row r ≤ D.row r)
    (hd : ∀ r ∈ k.rows, E.direct r ≤ D.direct r + g r + u r)
    (hl : ∀ r c, E.link r c ≤ D.link r c)
    (hc : ∀ c, E.column c ≤ D.column c) :
    E.minimum ≤ D.cost k + (∑ r ∈ k.rows, g r) + ∑ r ∈ k.rows, u r := by
  have hh : ∑ r, E.rowCost k r ≤ (∑ r, D.rowCost k r) +
      (∑ r ∈ k.rows, g r) + ∑ r ∈ k.rows, u r := by
    have he : univ.filter (· ∈ k.rows) = k.rows := by ext; simp
    rw [← he,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    by_cases hm : r ∈ k.rows
    · simp only [rowCost,hm,↓reduceIte,kept]
      linarith only [hd r hm,sum_le_sum (s := k.cols) fun c _ => hl r c]
    simp only [rowCost,hm,↓reduceIte,add_zero]
    exact hr r
  have he : ∑ c, E.colCost k c ≤ ∑ c, D.colCost k c := by
    refine sum_le_sum fun c _ => ?_
    unfold colCost
    split <;> [exact le_rfl;exact hc c]
  refine (min_le E k).trans ?_
  rw [cost,cost]
  linarith only [hh,he]

end Capacity

end LinearCycles.ListChoice
end
