module

public import LinearCycles.CappedNumerator

/-! Inserting corrections changes a numerator by at most twice their total magnitude. The cap can only decrease the factor predicted by the signed sum. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Capped
variable {A : Type} {R U : Finset A} {f g : A → ℝ} {x y t : ℝ}

theorem empty (f : A → ℝ) : value ∅ f = 1 := by
  rw [value,uncapped,sum_empty,exp_zero]
  rw [sum_empty]
  exact log_nonneg (by norm_num)

variable [DecidableEq A]

theorem insertion (hr : U ⊆ R) (f : A → ℝ) :
    -(∑ i ∈ R \ U, |f i|) ≤ exponent R f - exponent U f ∧
      exponent R f - exponent U f ≤ ∑ i ∈ R \ U, f i := by
  let p (i : A) := max (f i) 0
  let q (i : A) := max (-f i) 0
  have hs : (∑ i ∈ R \ U, f i) = (∑ i ∈ R \ U, p i) - (∑ i ∈ R \ U, q i) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [p,q,max_def]
    split_ifs <;> linarith
  have hh : (∑ i ∈ R \ U, q i) ≤ (∑ i ∈ R \ U, |f i|) :=
    sum_le_sum fun i _ => max_le (neg_le_abs _) (abs_nonneg _)
  have ht : 0 ≤ ∑ i ∈ R \ U, p i := sum_nonneg fun _ _ => le_max_right _ _
  rw [capped,capped,hs,← sum_sdiff (f := p) hr,← sum_sdiff (f := q) hr]
  simp only [min_def,p,q] at *
  split_ifs <;> constructor <;> linarith

theorem add_bound (hr : U ⊆ R) (f : A → ℝ) :
    |value R f - value U f| ≤ 2 * ∑ i ∈ R \ U, |f i| := by
  obtain ⟨hl,hu⟩ := insertion hr f
  exact (exp_diff (ceiling R f) (ceiling U f)).trans
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hl,hu.trans (sum_le_sum fun _ _ => le_abs_self _)⟩)
      (by norm_num))

theorem add_ratio (hr : U ⊆ R) (f : A → ℝ) :
    value R f ≤ value U f * exp (∑ i ∈ R \ U, f i) := by
  rw [value,value,← exp_add,exp_le_exp,add_comm]
  exact sub_le_iff_le_add.mp (insertion hr f).2

omit [DecidableEq A] in
theorem near_one (R : Finset A) (f : A → ℝ) :
    |value R f - 1| ≤ 2 * ∑ i ∈ R, |f i| := by
  simpa only [empty,sdiff_empty] using add_bound (empty_subset R) f

theorem linear_error (hr : U ⊆ R) (ht : (∑ i ∈ R, |f i|) ≤ t) :
    value U f - value R f ≤ -(∑ i ∈ R \ U, f i) + 5*t * ∑ i ∈ R \ U, |f i| := by
  have hu : (∑ i ∈ U, |f i|) ≤ t :=
    (sum_le_sum_of_subset_of_nonneg hr fun _ _ _ => abs_nonneg _).trans ht
  have hd := abs_sum_le_sum_abs (fun i => f i) (R \ U)
  have hn : 0 ≤ ∑ i ∈ R \ U, |f i| := sum_nonneg fun _ _ => abs_nonneg _
  by_cases h : t < log 2
  · have he := slope (exponent U f) (exponent R f)
    rw [← value,← value,uncapped (hu.trans h.le),uncapped (ht.trans h.le),← sum_sdiff (f := f) hr] at he
    have hm : |value U f - 1| ≤ 5*t := by
      linarith only [near_one U f,hu,abs_nonneg (value U f - 1)]
    have hb := (le_abs_self ((value U f - 1)*(-(∑ i ∈ R \ U, f i))))
    rw [abs_mul,abs_neg] at hb
    exact le_trans he (by linarith only [hb.trans (mul_le_mul hm hd (abs_nonneg _) (by
      linarith only [hm,abs_nonneg (value U f - 1)]))])
  have ha := add_bound hr f
  rw [abs_sub_comm] at ha
  have hl : 3 ≤ 5*t := by linarith only [le_of_not_gt h,log_two_gt_d9]
  linarith only [(le_abs_self _).trans ha,(le_abs_self _).trans hd,mul_le_mul_of_nonneg_right hl hn]

end Capped

end LinearCycles.ListChoice
end
