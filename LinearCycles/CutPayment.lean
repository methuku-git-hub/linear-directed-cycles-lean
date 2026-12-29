module

public import LinearCycles.CutOptimality

/-! A feasible flow through the capacities lost in a deletion bounds the drop in the minimum. The cut used in this estimate may change after each deletion. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

namespace Capacity
variable {R C : Type} [Fintype R] [Fintype C] {D E : Capacity R C} {k : Cut R C}
    {r : R} {c : C}

structure Pays (D E : Capacity R C) (d : R → ℝ) (f : R → C → ℝ) : Prop where
  nn : ∀ r c, 0 ≤ f r c
  source : ∀ r, E.row r + (d r + ∑ c, f r c) ≤ D.row r
  row : ∀ r, E.direct r + d r ≤ D.direct r
  link : ∀ r c, E.link r c + f r c ≤ D.link r c
  sink : ∀ c, E.column c + (∑ r, f r c) ≤ D.column c

namespace Pays
variable {d : R → ℝ} {f : R → C → ℝ} (hp : D.Pays E d f)
include hp

theorem at_row (k : Cut R C) (r : R) :
    E.rowCost k r + (d r + ∑ c ∈ k.cols, f r c) ≤ D.rowCost k r := by
  unfold rowCost
  split
  · have he := sum_le_sum (s := k.cols) fun c _ => hp.link r c
    rw [sum_add_distrib] at he
    unfold kept
    linarith only [hp.row r,he]
  exact le_trans (add_le_add le_rfl (add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hp.nn _ _))) (hp.source r)

theorem at_col (k : Cut R C) (c : C) :
    E.colCost k c + (∑ r, f r c) ≤ D.colCost k c + (if c ∈ k.cols then ∑ r, f r c else 0) := by
  unfold colCost
  split
  · exact le_rfl
  rw [add_zero]
  exact hp.sink c

theorem any_cut (k : Cut R C) :
    E.cost k + (∑ r, (d r + ∑ c, f r c)) ≤ D.cost k := by
  have he := sum_le_sum (s := univ) fun r _ => hp.at_row k r
  have hf := sum_le_sum (s := univ) fun c _ => hp.at_col k c
  simp only [sum_add_distrib] at he hf
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_comm (s := k.cols)] at hf
  unfold cost
  rw [sum_add_distrib,sum_comm (s := (univ : Finset R)) (t := (univ : Finset C))]
  linarith only [he,hf]

theorem drop : E.minimum + (∑ r, (d r + ∑ c, f r c)) ≤ D.minimum :=
  (add_le_add (E.min_le D.best) le_rfl).trans (hp.any_cut _)

end Pays

theorem monotone (hr : ∀ r, E.row r ≤ D.row r) (hd : ∀ r, E.direct r ≤ D.direct r)
    (hl : ∀ r c, E.link r c ≤ D.link r c) (hc : ∀ c, E.column c ≤ D.column c) :
    E.minimum ≤ D.minimum := by
  have hp : D.Pays E (fun _ => 0) (fun _ _ => 0) :=
    ⟨fun _ _ => le_rfl,fun r => by simpa using hr r,fun r => by simpa using hd r,
      fun r c => by simpa using hl r c,fun c => by simpa using hc c⟩
  simpa using hp.drop

end Capacity

end LinearCycles.ListChoice
end
