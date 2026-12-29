module

public import LinearCycles.RelativeDeviation

/-! Pointwise and mean square cost of replacing the centered numerator by the actual multiplier minus one. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Retained
open Lists
variable {D : Lists I V Ω} {x : Proposals Ω} {P : Law (Proposals Ω)}
    {q : Item Ω} {v : V} {R U : Retained V} {r : Key V → ℝ}
    {F : Proposals Ω → Key V → ℝ} {T : I → V → ℝ} {N : ℕ} {t : Proposals Ω → ℝ}
    {c e : ℝ} {g : V → ℝ}

def remainder (R : Retained V) (D : Lists I V Ω) (P : Law (Proposals Ω))
    (F : Proposals Ω → Key V → ℝ) (T : I → V → ℝ) (N : ℕ) (q : Item Ω) (x : Proposals Ω) :=
  R.factor D P F T N q x - 1 - (R.numerator D q (F x) x - R.normalizer D q P F)

variable (hm : 2/3 ≤ R.normalizer D q P F)
include hm

theorem base_residual (x : Proposals Ω) :
    |R.baseRate D q P F x - 1 - (R.numerator D q (F x) x - R.normalizer D q P F)| ≤
      2 * |R.normalizer D q P F - 1| := by
  have hh := rates hm x
  have hd : 0 < R.normalizer D q P F := by linarith only [hm]
  have ht : |R.baseRate D q P F x - 1| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [hh.1],by linarith only [hh.2.1,hh.2.2]⟩
  have he : R.baseRate D q P F x * R.normalizer D q P F = R.numerator D q (F x) x :=
    div_mul_cancel₀ _ hd.ne'
  refine le_trans (b := |(R.baseRate D q P F x - 1) * (1 - R.normalizer D q P F)|)
    (le_of_eq (congrArg abs (by linarith only [he]))) ?_
  rw [abs_mul,abs_sub_comm (1:ℝ)]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

theorem residual_square (T : I → V → ℝ) (N : ℕ) (x : Proposals Ω) :
    R.remainder D P F T N q x ^ 2 ≤
      18 * D.mixing T N q.1 x + 8 * |R.normalizer D q P F - 1| ^ 2 := by
  have hc := D.mix_range T N q.1 x
  have he := relative_error hm hc x
  have hb := base_residual hm x
  have h₁ := pow_le_pow_left₀ he.1 he.2 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h₂
  unfold remainder factor
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hc.2 hc.1,
    sq_nonneg ((R.relative D q P F x (D.mixing T N q.1 x) - R.baseRate D q P F x) -
      (R.baseRate D q P F x - 1 - (R.numerator D q (F x) x - R.normalizer D q P F)))]

theorem mean_residual (hh : P.mean (D.mixing T N q.1) ≤ e)
    (hd : |R.normalizer D q P F - 1| ≤ c) :
    P.mean (fun x => R.remainder D P F T N q x ^ 2) ≤ 18*e + 8*c^2 := by
  refine (P.mono (residual_square hm T N)).trans ?_
  rw [Law.plus,Law.scale,Law.mean_const]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num)) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hd 2) (by norm_num))

end Retained

end LinearCycles.ListChoice
end
