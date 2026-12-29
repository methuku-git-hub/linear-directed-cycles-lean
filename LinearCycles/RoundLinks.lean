module

public import LinearCycles.RoundPremium

/-! Average the row, column and discounted link multipliers. Only the global columns have a premium. -/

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
theorem slackCost_nn (F : RoundData I V Ω) : 0 ≤ F.slackCost := by
  have := F.trial.pos
  unfold slackCost trialRate
  positivity

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem le_costFactor (F : RoundData I V Ω) : 1 + F.slackCost ≤ F.costFactor :=
  le_add_of_nonneg_right (by have := F.premiumCost_nn; positivity)

theorem col_true (F : RoundData I V Ω) (c : Item Ω ⊕ Item Ω) (x : Proposals Ω) :
    F.col true c x = F.row true (Limits.origin c) x * F.boost c x := by cases c <;> rfl

namespace Ready
variable (hr : F.Ready)
include hr

theorem change_range (hu : F.S.Subrule F.D q R) (b : Bool) (x : Proposals Ω) :
    0 ≤ F.change b q R x ∧ F.change b q R x ≤ 3 := by
  cases b with
  | true => exact hr.round.toSmooth.range hu x
  | false =>
    have hh := Retained.rates (hr.round.toPrepared.floor hu.2 hu.1) x
    exact ⟨hh.1.trans hh.2.1,hh.2.2⟩

theorem row_bounds (b : Bool) (q : Item Ω) (x : Proposals Ω) :
    0 ≤ F.row b q x ∧ F.row b q x ≤ 3 :=
  hr.change_range (F.S.sub_full _ q) b x

theorem change_mean (hu : F.S.Subrule F.D q R) :
    1 ≤ F.P.mean (F.change true q R) ∧ F.P.mean (F.change true q R) ≤ 1 + F.slackCost := by
  have he := hr.round.toSmooth.expectation hu
  exact ⟨he.1,he.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rate_anti F.L.large (by decide : 100 ≤ 2000)) F.trial.pos.le)
      (by norm_num)))⟩

theorem row_mean (q : Item Ω) : F.P.mean (F.row true q) ≤ F.costFactor :=
  (hr.change_mean (F.S.sub_full _ q)).2.trans F.le_costFactor

theorem col_mean (c : Item Ω ⊕ Item Ω) : F.P.mean (F.col true c) ≤ F.costFactor := by
  rw [funext (F.col_true c)]
  exact (hr.increase c).single F.slackCost_nn (hr.row_bounds true _)
    (hr.change_mean (F.S.sub_full _ _)).2

theorem link_mean (q : Item Ω) (c : Item Ω ⊕ Item Ω) :
    F.P.mean (fun x => F.discount q c * (F.row true q x * F.col true c x)) ≤ F.costFactor := by
  simp only [col_true]
  let t := Limits.origin c
  have hu : 0 ≤ F.dropRate * F.S.interaction F.D F.N q t :=
    mul_nonneg hr.drop_nn (F.S.interaction_nn _ _ _ _)
  refine (hr.increase c).product hu F.slackCost_nn (hr.row_bounds true q)
    (hr.row_bounds true t) ?_
  refine (hr.round.toSmooth.product (F.S.sub_full _ q) (F.S.sub_full _ t)).trans
    (add_le_add le_rfl ?_)
  exact le_mul_of_one_le_left (mul_nonneg F.trial.pos.le (by unfold trialRate; positivity))
    (by norm_num)

end Ready
end RoundData

end LinearCycles.ListChoice
end
