module

public import LinearCycles.SignalCovariance

/-! The permissible size of the signal slope follows after fixing the strong site exponent. Reserve space for the covariance term, the quadratic term and the interpolation fee. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace RoundData
open Lists Scheme Limits
variable [Fintype V] {F : RoundData I V Ω} {q t : Item Ω}
    {c : Item Ω ⊕ Item Ω} {R U : Retained V} {i j l : I} {a : V × V}
    {x y : Proposals Ω} {v z : V} {w u : ℝ} {b : Bool}
    {κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
open Filter
variable {N d : ℕ}

def feeRate (N : ℕ) := (N:ℝ)^(-(2:ℝ)/1000)

structure SignalScale (N d : ℕ) : Prop where
  slow : signalSlope N d ≤ endCount N
  fee : 1440 * signalSlope N d * allowance N ≤ feeRate N
  linear : 6480 * signalSlope N d * hitRate N ≤ pinCap N
  square : 86400 * (signalSlope N d)^2 * allowance N * endCount N ≤ pinCap N

theorem signal_scale (d : ℕ) : ∀ᶠ N in atTop, SignalScale N d := by
  filter_upwards [eventually_ge_atTop 1,
    log_compare (1000*((d:ℝ)+1)) (by positivity) (by norm_num : (0:ℝ) < 1/10000),
    Sampling.scale_compare 1440 (by norm_num : (1:ℝ)/10000 + -3/1000 < -2/1000),
    Sampling.scale_compare 6480 (by norm_num : (1:ℝ)/10000 + -6/1000 < -1/1000),
    Sampling.scale_compare 86400
      (by norm_num : (1:ℝ)/10000 + 1/10000 + -3/1000 + 1/10000 < -1/1000)]
    with N hn hl hf he hh
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans_le hn'
  rw [rpow_zero,mul_one] at hl
  have hs : signalSlope N d ≤ endCount N := hl
  have ht : 0 ≤ signalSlope N d := by
    have := log_nonneg hn'
    unfold signalSlope
    positivity
  rw [rpow_add hp] at hf he
  rw [rpow_add hp,rpow_add hp,rpow_add hp] at hh
  refine ⟨hs,?_,?_,?_⟩
  · unfold feeRate allowance
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (by positivity))
      (by norm_num)) hf
  · unfold pinCap hitRate
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (by positivity))
      (by norm_num)) he
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hs 2) (by norm_num))
    (by unfold allowance; positivity)) (by unfold endCount; positivity)).trans ?_
  unfold allowance endCount pinCap
  linarith only [hh]

theorem fee_le (hn : 1 ≤ (N:ℝ)) : feeRate N ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos hn (by norm_num)

end RoundData

end LinearCycles.ListChoice
end
