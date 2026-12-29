module

public import LinearCycles.CutRowDrift

/-! For column changes charge only the cost paid by the old cut for that column. This quantity is bounded separately by its removal cost. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

namespace Charges
variable {R C : Type} [Fintype R] [Fintype C] {D E : Charges R C} {k : Cut R C}
    {r : R} {c : C} {w : R → ℝ} {b : C → ℝ} {η : ℝ}
variable {f f' d d' a e : R → ℝ} {g g' u : C → ℝ} {z : R → C → ℝ}

omit [Fintype R] [Fintype C] in
theorem alt_nn (hd : D.Valid) (k : Cut R C) (c : C) : 0 ≤ D.net.altCol k c := by
  rw [Capacity.altCol]
  split
  · exact sum_nonneg fun r _ => hd.net.2.2.1 r c
  exact hd.net.2.2.2 _

theorem alt_le (hk : D.net.Minimizes k) (c : C) : D.net.altCol k c ≤ D.net.column c := by
  unfold Capacity.altCol
  split
  next h => exact hk.col_bound h
  exact le_rfl

theorem alt_sum (hd : D.Valid) (hk : D.net.Minimizes k) :
    ∑ c, D.net.altCol k c ≤ D.net.minimum := by
  rw [← hk.value,Capacity.along_columns]
  refine le_add_of_nonneg_left (sum_nonneg fun r _ => ?_)
  split <;> [exact hd.net.2.1 r;exact hd.row r]

omit [Fintype R] [Fintype C] in
theorem col_change (hd : D.Valid) (k : Cut R C)
    (hz : ∀ r c, 0 ≤ z r c ∧ z r c ≤ 1) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 6)
    (hg : ∀ c, |g c - g' c| ≤ u c) (c : C) :
    |(D.applyAt f g z d).altCol k c - (D.applyAt f g' z d).altCol k c| ≤
      D.net.altCol k c * (6*u c) := by
  have hu := (abs_nonneg _).trans (hg c)
  by_cases h : c ∈ k.cols
  · simp only [Capacity.altCol,h,↓reduceIte,Capacity.used,applyAt,moved]
    rw [← sum_sub_distrib,Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => changes_by (hd.net.2.2.1 r c) ?_)
    rw [mul_comm (f r) (g c),mul_comm (f r) (g' c)]
    exact changed_link (hz r c) (hf r) (hg c)
  simp only [Capacity.altCol,h,↓reduceIte,applyAt,moved]
  exact changes_by (hd.net.2.2.2 c) ((hg c).trans (by linarith only [hu]))

theorem col_drift (hd : D.Valid) (k : Cut R C)
    (hz : ∀ r c, 0 ≤ z r c ∧ z r c ≤ 1) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 6)
    (hg : ∀ c, |g c - g' c| ≤ u c) :
    |(D.applyAt f g z d).cost k - (D.applyAt f g' z d).cost k| ≤
      ∑ c, D.net.altCol k c * (6*u c) := by
  rw [Capacity.along_columns,Capacity.along_columns]
  simp only [applyAt,moved,add_sub_add_left_eq_sub]
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => col_change hd k hz hf hg c)

theorem variation (hd : D.Valid) (hk : D.net.Minimizes k)
    (hz : ∀ r c, 0 ≤ z r c ∧ z r c ≤ 1) (hg : ∀ c, 0 ≤ g c ∧ g c ≤ 6)
    (hf' : ∀ r, 0 ≤ f' r ∧ f' r ≤ 6)
    (hf : ∀ r, |f r - f' r| ≤ a r) (he : ∀ r ∈ k.rows, |d r - d' r| ≤ e r)
    (hn : ∀ r, 0 ≤ e r) (hc : ∀ c, |g c - g' c| ≤ u c) :
    |(D.applyAt f g z d).cost k - (D.applyAt f' g' z d').cost k| ≤
      (∑ r, D.row r * (e r + 6*a r)) + ∑ c, D.net.altCol k c * (6*u c) :=
  (abs_sub_le _ ((D.applyAt f' g z d').cost k) _).trans
    (add_le_add (row_drift hd hk hz hg hf he hn) (col_drift hd k hz hf' hc))

end Charges

end LinearCycles.ListChoice
end
