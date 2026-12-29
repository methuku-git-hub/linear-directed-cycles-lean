module

public import LinearCycles.RoundMargins

/-! Control the mass variance and quadratic penalty after the interpolation. The bounds use the same premium error scale as the cut. -/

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

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem tiny (F : RoundData I V Ω) {h : ℕ} (hh : 1 ≤ h) :
    F.p * trialRate F.N h ≤ F.premiumCost :=
  mul_le_mul_of_nonneg_left (rate_charge F.L.large hh) F.trial.pos.le

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem slack_le (F : RoundData I V Ω) : F.slackCost ≤ 3*F.premiumCost :=
  mul_le_mul_of_nonneg_left (F.tiny (by decide : 1 ≤ 100)) (by norm_num)

namespace Ready
variable (hr : F.Ready)
include hr

theorem weak_small (i : I) :
    F.P.mean (fun x => (F.mass i true x - F.mass i false x)^2) ≤ 18 * F.premiumCost := by
  have he := mul_le_mul_of_nonneg_left (weak_scale F.L.large).2.1 F.trial.pos.le
  unfold premiumCost
  linarith only [hr.mass_diff_second i,he]

theorem variance (hs : F.Thin) (hi : i ∈ F.s.waiting) :
    F.P.mean (fun x => (F.mass i true x - F.P.mean (F.mass i true))^2) ≤
      38 * F.premiumCost := by
  refine (split_variance F.P _ (F.mass i false)).trans ?_
  linarith only [hr.hard_small hs hi,hr.weak_small i]

theorem quadratic_mean (hs : F.Thin) (hi : i ∈ F.s.waiting) :
    F.P.mean (fun x => ((F.moved i true x).mass - 1)^2 / 2) ≤
      ((F.old i).net.mass - 1)^2 / 2 + 37 * F.premiumCost := by
  have he := hr.variance hs hi
  rw [centered_square] at he
  have hm : (F.old i).net.mass = rawAmount F.s i := F.total_family i
  simp only [mass_eq,hm,div_eq_mul_inv,Law.scale_right]
  rw [centered_square]
  linarith only [he,hr.mean_shift hi,F.slack_le]

theorem fees_mean (i : I) : F.P.mean (F.fees i) ≤ 4 * F.premiumCost := by
  have hn : 0 ≤ allowance F.N := by unfold allowance; positivity
  have hh := (hr.round.rare i).trans (F.tiny (by decide : 1 ≤ 2000))
  have he := (mul_le_mul_of_nonneg_left hh hn).trans
    (mul_le_of_le_one_left F.premiumCost_nn (weak_scale F.L.large).1)
  have hd := mul_le_mul_of_nonneg_left (hr.maximum_mean i)
    (show 0 ≤ (F.N:ℝ)^(-(2:ℝ)/1000) by positivity)
  have hx : (F.N:ℝ)^(-(2:ℝ)/1000) * F.P.mean (F.maximum i) ≤ F.premiumCost := by
    refine hd.trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (weak_scale F.L.large).2.2 F.trial.pos.le
  unfold fees
  rw [Law.plus,Law.scale,Law.scale]
  linarith only [he,hx]

end Ready
end RoundData

end LinearCycles.ListChoice
end
