module

public import LinearCycles.BipartiteCut

/-! Changing a single side of a minimizing cut cannot save capacity. We choose a minimizing cut in which every retained row has positive weight. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

namespace Capacity
variable {R C : Type} [Fintype R] [Fintype C] {D E : Capacity R C} {k : Cut R C}
    {r : R} {c : C}

def used (D : Capacity R C) (k : Cut R C) (c : C) :=
  ∑ r ∈ k.rows, D.link r c

def altCol (D : Capacity R C) (k : Cut R C) (c : C) :=
  if c ∈ k.cols then D.used k c else D.column c

theorem along_columns (D : Capacity R C) (k : Cut R C) :
    D.cost k = (∑ r, if r ∈ k.rows then D.direct r else D.row r) + ∑ c, D.altCol k c := by
  rw [expanded,add_assoc,sum_comm (s := k.rows)]
  congr 1
  rw [← show univ.filter (· ∈ k.cols) = k.cols by ext; simp,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun c _ => by unfold altCol colCost used; split_ifs <;> simp

theorem le_at {J : Type} [Fintype J] {f g : J → ℝ} (j : J)
    (he : ∑ i, f i ≤ ∑ i, g i) (hh : ∀ i, i ≠ j → f i = g i) : f j ≤ g j := by
  rw [← sub_nonpos,← sum_sub_distrib] at he
  rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hi => sub_eq_zero.mpr (hh i hi))] at he
  exact sub_nonpos.mp he

theorem Minimizes.row_bound (hk : D.Minimizes k) (hr : r ∈ k.rows) :
    D.kept k r ≤ D.row r := by
  let t : Cut R C := ⟨k.rows.erase r,k.cols⟩
  have he : (∑ i, D.rowCost k i) ≤ ∑ i, D.rowCost t i :=
    le_of_add_le_add_right (hk t)
  have hh (i) (hi : i ≠ r) : D.rowCost k i = D.rowCost t i := by
    simp [rowCost,kept,t,hi]
  simpa [rowCost,hr,t] using le_at r he hh

theorem Minimizes.col_bound (hk : D.Minimizes k) (hc : c ∈ k.cols) :
    D.used k c ≤ D.column c := by
  let t : Cut R C := ⟨k.rows,k.cols.erase c⟩
  have hu := hk t
  rw [along_columns,along_columns D t] at hu
  have he : (∑ j, D.altCol k j) ≤ ∑ j, D.altCol t j := le_of_add_le_add_left hu
  have hh (j) (hj : j ≠ c) : D.altCol k j = D.altCol t j := by
    simp [altCol,used,t,hj]
  simpa [altCol,hc,t] using le_at c he hh

def Proper (D : Capacity R C) (k : Cut R C) :=
  D.Minimizes k ∧ ∀ r ∈ k.rows, 0 < D.row r

theorem Nonnegative.proper (hd : D.Nonnegative) : ∃ k, D.Proper k := by
  let t : Cut R C := ⟨D.best.rows.filter (fun r => 0 < D.row r),D.best.cols⟩
  refine ⟨t,fun k => le_trans ?_ (D.best_min k),fun _ hr => (mem_filter.mp hr).2⟩
  unfold Capacity.cost
  refine add_le_add (sum_le_sum fun r _ => ?_) le_rfl
  simp only [rowCost,t,mem_filter]
  by_cases hr : r ∈ D.best.rows
  · by_cases hp : 0 < D.row r
    · simp only [hr,hp,and_self,↓reduceIte]; exact le_rfl
    simp only [hr,hp,and_false,↓reduceIte]
    exact (le_of_not_gt hp).trans (hd.kept _ _)
  simp [hr]

theorem Minimizes.row_total (hk : D.Minimizes k) (r : R) : D.rowCost k r ≤ D.row r := by
  unfold rowCost
  split <;> [exact hk.row_bound ‹_›;exact le_rfl]

end Capacity

end LinearCycles.ListChoice
end
