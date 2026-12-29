module

public import LinearCycles.ScoreShift
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Cap the positive part of the exponent at log 2. Writing the result as a minimum makes its Lipschitz bound immediate. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Capped
variable {A : Type} {R U : Finset A} {f g : A → ℝ} {x y t : ℝ}

def exponent (R : Finset A) (f : A → ℝ) :=
  min (∑ i ∈ R, f i) (log 2 - ∑ i ∈ R, max (-(f i)) 0)

def value (R : Finset A) (f : A → ℝ) := exp (exponent R f)

theorem capped (R : Finset A) (f : A → ℝ) :
    exponent R f = min (∑ i ∈ R, max (f i) 0) (log 2) - ∑ i ∈ R, max (-(f i)) 0 := by
  have hh : ∑ i ∈ R, f i = (∑ i ∈ R, max (f i) 0) - ∑ i ∈ R, max (-(f i)) 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [max_def]
    split_ifs <;> linarith
  unfold exponent
  rw [hh,min_sub_sub_right]

theorem uncapped (ht : (∑ i ∈ R, |f i|) ≤ log 2) : exponent R f = ∑ i ∈ R, f i := by
  refine min_eq_left (le_sub_iff_add_le.mpr ?_)
  rw [← sum_add_distrib]
  refine le_trans (sum_le_sum fun i _ => ?_) ht
  simp only [max_def]
  split <;> linarith [le_abs_self (f i),abs_nonneg (f i)]

theorem ceiling (R : Finset A) (f : A → ℝ) : exponent R f ≤ log 2 :=
  (min_le_right _ _).trans (sub_le_self _ (sum_nonneg fun _ _ => le_max_right _ _))

theorem bounds (R : Finset A) (f : A → ℝ) : 0 < value R f ∧ value R f ≤ 2 :=
  ⟨exp_pos _,(exp_le_exp.mpr (ceiling R f)).trans_eq (exp_log (by norm_num))⟩

theorem slope (x y : ℝ) : exp x - exp y ≤ exp x * (x-y) := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,add_sub_cancel] at hh
  linarith only [hh]

theorem exp_diff (hx : x ≤ log 2) (hy : y ≤ log 2) :
    |exp x - exp y| ≤ 2 * |x-y| := by
  have hb (u v : ℝ) (hu : u ≤ log 2) : exp u - exp v ≤ 2 * |u-v| := by
    refine (slope u v).trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos u).le).trans ?_)
    exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr hu).trans_eq (exp_log (by norm_num)))
      (abs_nonneg _)
  rw [abs_le]
  have hh := hb y x hy
  rw [abs_sub_comm] at hh
  exact ⟨by linarith only [hh],hb x y hx⟩

theorem change (R : Finset A) (f g : A → ℝ) :
    |value R f - value R g| ≤ 2 * ∑ i ∈ R, |f i - g i| := by
  refine (exp_diff (ceiling R f) (ceiling R g)).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hs : |(∑ i ∈ R, f i) - ∑ i ∈ R, g i| ≤ ∑ i ∈ R, |f i - g i| := by
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hn : |(∑ i ∈ R, max (-f i) 0) - ∑ i ∈ R, max (-g i) 0| ≤
      ∑ i ∈ R, |f i - g i| := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have hh := abs_le.mp (le_refl |f i - g i|)
    rw [abs_le]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith [abs_nonneg (f i - g i)]
  rw [abs_le] at hs hn ⊢
  simp only [exponent,min_def]
  split_ifs <;> constructor <;> linarith

end Capped

end LinearCycles.ListChoice
end
