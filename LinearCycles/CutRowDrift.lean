module

public import LinearCycles.CutAverage

/-! For a fixed minimum cut a change of row factors costs at most six times the incident row mass. The direct price is estimated separately. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

namespace Charges
variable {R C : Type} [Fintype R] [Fintype C] {D E : Charges R C} {k : Cut R C}
    {r : R} {c : C} {w : R → ℝ} {b : C → ℝ} {η : ℝ}
variable {f f' d d' a e : R → ℝ} {g g' u : C → ℝ} {z : R → C → ℝ}

def applyAt (D : Charges R C) (f : R → ℝ) (g : C → ℝ) (z : R → C → ℝ)
    (d : R → ℝ) : Capacity R C :=
  D.moved (fun r _ => f r) (fun c _ => g c) z (fun r _ => d r) ()

theorem changed_link {x y h t v : ℝ} (hz : 0 ≤ t ∧ t ≤ 1) (hg : 0 ≤ h ∧ h ≤ 6)
    (hf : |x-y| ≤ v) : |t*(x*h) - t*(y*h)| ≤ 6*v := by
  have hv := (abs_nonneg _).trans hf
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_nonneg hg.1]
  refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) hg.1) hz.2).trans ?_
  rw [mul_comm 6]
  exact mul_le_mul hf hg.2 hg.1 hv

theorem changes_by {w x y t : ℝ} (hw : 0 ≤ w) (he : |x-y| ≤ t) :
    |w*x-w*y| ≤ w*t := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left he hw

theorem row_change (hd : D.Valid) (hk : D.net.Minimizes k)
    (hz : ∀ r c, 0 ≤ z r c ∧ z r c ≤ 1) (hg : ∀ c, 0 ≤ g c ∧ g c ≤ 6)
    (hf : ∀ r, |f r - f' r| ≤ a r) (he : ∀ r ∈ k.rows, |d r - d' r| ≤ e r)
    (hn : ∀ r, 0 ≤ e r) (r : R) :
    |(D.applyAt f g z d).rowCost k r - (D.applyAt f' g z d').rowCost k r| ≤
      D.row r * (e r + 6*a r) := by
  have ha := (abs_nonneg _).trans (hf r)
  by_cases h : r ∈ k.rows
  · simp only [Capacity.rowCost,h,↓reduceIte,Capacity.kept,applyAt,moved]
    rw [add_sub_add_comm,← sum_sub_distrib,mul_add]
    refine (abs_add_le _ _).trans (add_le_add (changes_by (hd.row _) (he r h)) ?_)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ =>
      changes_by (hd.net.2.2.1 r c) (changed_link (hz r c) (hg c) (hf r))).trans ?_)
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (le_add_of_nonneg_left (hd.net.2.1 r)).trans (hk.row_bound h)
  simp only [Capacity.rowCost,h,↓reduceIte,applyAt,moved]
  exact changes_by (hd.row _) ((hf r).trans (by linarith only [hn r,ha]))

theorem row_drift (hd : D.Valid) (hk : D.net.Minimizes k)
    (hz : ∀ r c, 0 ≤ z r c ∧ z r c ≤ 1) (hg : ∀ c, 0 ≤ g c ∧ g c ≤ 6)
    (hf : ∀ r, |f r - f' r| ≤ a r) (he : ∀ r ∈ k.rows, |d r - d' r| ≤ e r)
    (hn : ∀ r, 0 ≤ e r) :
    |(D.applyAt f g z d).cost k - (D.applyAt f' g z d').cost k| ≤
      ∑ r, D.row r * (e r + 6*a r) := by
  rw [Capacity.cost,Capacity.cost,show (D.applyAt f g z d).colCost k =
    (D.applyAt f' g z d').colCost k from rfl,add_sub_add_right_eq_sub,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => row_change hd hk hz hg hf he hn r)

end Charges

end LinearCycles.ListChoice
end
