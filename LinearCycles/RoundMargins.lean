module

public import LinearCycles.MassChange

/-! Power margins for the quadratic penalty and the two fees. The high exponent is chosen after the geometry and before the strong site threshold. -/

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
variable {N m B₁ : ℕ}

structure Thin (F : RoundData I V Ω) : Prop where
  high : 200 ≤ F.K
  deep : 100*F.K ≤ F.d
  growth : exp (4*F.S.horizon) ≤ (F.N:ℝ)^F.K
  strong : StrongCap F.D F.s (trialRate F.N (F.d/2+F.K))

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem thin (hs : F.S.LossScale F.N F.K B₁ F.d) (hd : 100*F.K ≤ F.d)
    (hw : StrongCap F.D F.s (trialRate F.N (F.d/2+F.K))) : F.Thin :=
  ⟨hs.high,hd,(le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ F.L.large)).trans hs.multiplier,hw⟩

theorem rate_charge (hn : 1 ≤ (N:ℝ)) (hm : 1 ≤ m) : trialRate N m ≤ surcharge N := by
  refine (rate_anti hn hm).trans ?_
  rw [trialRate,pow_one,one_div,← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le hn (by norm_num : -(1:ℝ) ≤ -8/10000)

theorem weak_scale (hn : 1 ≤ (N:ℝ)) : allowance N ≤ 1 ∧
    allowance N * endCount N ≤ surcharge N ∧
    (N:ℝ)^(-(2:ℝ)/1000) * endCount N ≤ surcharge N := by
  have hp := zero_lt_one.trans_le hn
  unfold allowance endCount surcharge
  rw [← rpow_add hp,← rpow_add hp]
  exact ⟨rpow_le_one_of_one_le_of_nonpos hn (by norm_num),
    rpow_le_rpow_of_exponent_le hn (by norm_num),
    rpow_le_rpow_of_exponent_le hn (by norm_num)⟩

namespace Ready
variable (hr : F.Ready)
include hr

theorem hard_scale (hs : F.Thin) :
    36 * F.reach^2 * trialRate F.N (F.d/2+F.K) ≤ trialRate F.N 100 := by
  have ht := hr.round.charge.four
  have hp := hr.round.charge.pos
  have hh := hs.high
  have hd := hs.deep
  have hu : 36 ≤ (F.N:ℝ)^3 :=
    le_trans (by norm_num : (36:ℝ) ≤ 4^3) (pow_le_pow_left₀ (by norm_num) ht 3)
  have he : F.reach ≤ (F.N:ℝ)^(2+F.K) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hs.growth (by positivity)
  rw [trialRate,trialRate,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hu (pow_le_pow_left₀ F.reach_nn he 2) (sq_nonneg _) (by positivity))
    (by positivity)).trans ?_
  rw [← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ F.L.large (by omega)

theorem hard_small (hs : F.Thin) (hi : i ∈ F.s.waiting) :
    F.P.mean (fun x => (F.mass i false x - F.P.mean (F.mass i false))^2) ≤ F.premiumCost := by
  refine (hr.hard_variance hi hs.strong (by unfold trialRate; positivity)).trans ?_
  rw [mul_comm _ F.p]
  exact mul_le_mul_of_nonneg_left ((hr.hard_scale hs).trans (rate_charge F.L.large (by decide)))
    F.trial.pos.le

end Ready
end RoundData

end LinearCycles.ListChoice
end
