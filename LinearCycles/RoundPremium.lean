module

public import LinearCycles.RoundData

/-! Package the hypotheses before a round and verify the expected and pointwise premium ratios on both copies of each list. -/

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

structure Ready (F : RoundData I V Ω) : Prop where
  round : F.S.Round F.D F.B F.T F.A F.N F.p F.θ F.s F.trial
  endScale : EndScale F.N F.d
  slope : F.dropRate ≤ F.ρ
  enforced : F.L.Enforced F.S F.D F.B F.Γ F.Y F.s.item
  within : F.L.Within F.S F.D F.B F.Γ F.Y F.ρ F.s
  first : ∀ a, F.S.valid a → F.P.mean (F.X a) ≤ F.p * trialRate F.N 210
  second : ∀ a, F.S.valid a → F.P.mean (fun x => (F.X a x)^2) ≤ F.p * trialRate F.N 1900
  size : squareFactor F.A ≤ (F.N:ℝ)

def slackCost (F : RoundData I V Ω) := 3 * (F.p * trialRate F.N 100)
def premiumCost (F : RoundData I V Ω) := F.p * surcharge F.N
def costFactor (F : RoundData I V Ω) := 1 + F.slackCost + 9 * F.premiumCost

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem premiumCost_nn (F : RoundData I V Ω) : 0 ≤ F.premiumCost :=
  mul_nonneg F.trial.pos.le (by unfold surcharge; positivity)

namespace Ready
variable (hr : F.Ready)
include hr

theorem base (i : I) : 1 ≤ F.Γ i :=
  (hr.round.pins.premium_range _ _ (by unfold priceScale; positivity) _ i).1

theorem drop_nn : 0 ≤ F.dropRate :=
  mul_nonneg (productFactor_nn hr.round.geo.growth.large) hr.round.intensity

theorem fixed : Fixed F.B F.Γ F.Y F.ρ :=
  ⟨hr.round.board,hr.base,fun _ => (exp_pos _).le,hr.drop_nn.trans hr.slope⟩

theorem valid (i : I) : (F.old i).Valid :=
  Limits.valid hr.fixed.premium (prices_nn hr.fixed.signal _ _ _ _ _) hr.round.weight _ _ _ _ _

theorem affordable : F.S.Affordable F.D F.B F.s.item F.N :=
  hr.enforced.affordable hr.fixed.signal

omit hr in
theorem price_low (i : I) (hk : (F.old i).net.Proper κ) (hq : q ∈ κ.rows) :
    0 < F.s.item q ∧ q.1 = i := by
  have hp : 0 < family F.s.item i q := hk.2 _ hq
  unfold family at hp
  split at hp
  next h => exact ⟨hp,h⟩
  exact (lt_irrefl _ hp).elim

theorem increase (c : Item Ω ⊕ Item Ω) :
    Charges.Increase F.P F.premiumCost (F.boost c) := by
  cases c with
  | inl t => exact Charges.constant_increase F.P F.premiumCost_nn
  | inr t =>
    have hm : 0 ≤ priceScale F.N F.K := by unfold priceScale; positivity
    have hp := zero_lt_one.trans_le (hr.base t.1)
    change Charges.Increase F.P _ (fun x => F.nextPremium x t.1 / F.Γ t.1)
    refine ⟨fun x => (one_le_div hp).mpr ?_,fun x => (div_le_iff₀ hp).mpr ?_,?_⟩
    · exact sub_nonneg.mp (rise_nn hr.round.pins hr.endScale.nn hm F.s F.τ (F.p^4) t.1 x)
    · exact premium_double hr.round.pins hr.endScale hm F.s F.τ (F.p^4) t.1 x
    have he := F.trial.expected_growth hr.round.pins hr.endScale hr.round.capped hm F.τ (F.p^4) t.1
    change F.P.mean (fun x => F.nextPremium x t.1 - F.Γ t.1) ≤ F.premiumCost * (F.Γ t.1-1) at he
    simp only [div_eq_mul_inv,Law.minus,Law.scale_right,Law.mean_const] at he ⊢
    rw [← div_eq_mul_inv,sub_le_iff_le_add,div_le_iff₀ hp]
    linarith only [he,F.premiumCost_nn]

end Ready
end RoundData

end LinearCycles.ListChoice
end
