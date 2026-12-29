module

public import LinearCycles.QuadraticCost

/-! Expected preliminary cost including both fees. Use a uniform explicit bound before absorbing the constant in the selection scale. -/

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

theorem drift_scale : ∀ᶠ N : ℕ in atTop, 43*surcharge N ≤ (N:ℝ)^(-(7:ℝ)/10000) :=
  Sampling.scale_compare 43 (by norm_num : -(8:ℝ)/10000 < -7/10000)

namespace Ready
variable (hr : F.Ready)
include hr

theorem minimum_le (hi : i ∈ F.s.waiting) : (F.old i).net.minimum ≤ 15/1000 :=
  (F.old i).net.value_bound.trans (hr.within i hi)

theorem cut_drift (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ) :
    F.P.mean (fun x => (F.moved i true x).cost κ) ≤
      (F.old i).net.minimum + 2 * F.premiumCost := by
  refine (hr.cut_mean hk).trans ?_
  have hh : (F.old i).net.minimum * (F.slackCost + 9*F.premiumCost) ≤
      15/1000 * (3*F.premiumCost + 9*F.premiumCost) :=
    mul_le_mul (hr.minimum_le hi) (add_le_add F.slack_le le_rfl)
      (add_nonneg F.slackCost_nn (mul_nonneg (by norm_num) F.premiumCost_nn)) (by norm_num)
  have ht := mul_le_mul (hr.amount hi).2 (F.tiny (by decide : 1 ≤ 100))
    (F.rate_budget _) (by norm_num)
  unfold costFactor
  linarith only [ht,hh,F.premiumCost_nn]

theorem estimate_mean (hs : F.Thin) (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ) :
    F.P.mean (F.estimate i κ) ≤ (F.old i).net.total + 43 * F.premiumCost := by
  unfold estimate value
  rw [Law.plus,Law.plus,Capacity.total]
  linarith only [hr.quadratic_mean hs hi,hr.cut_drift hi hk,hr.fees_mean i]

theorem preliminary (hs : F.Thin) (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ)
    (hn : 43*surcharge F.N ≤ (F.N:ℝ)^(-(7:ℝ)/10000)) :
    F.P.mean (F.estimate i κ) ≤ (F.old i).net.total + F.p * (F.N:ℝ)^(-(7:ℝ)/10000) := by
  refine (hr.estimate_mean hs hi hk).trans (add_le_add le_rfl ?_)
  unfold premiumCost
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hn F.trial.pos.le

end Ready
end RoundData

end LinearCycles.ListChoice
end
