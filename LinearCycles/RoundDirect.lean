module

public import LinearCycles.RoundExcess

/-! Control the clipped part of the new price on every retained row. The first term is averaged with each of its own comparison multipliers. -/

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

def oldPart (F : RoundData I V Ω) (q : Item Ω) :=
  min 1 (F.S.excess F.D F.B F.s.item q) + signalPrice F.D F.Y q

namespace Ready
variable (hr : F.Ready)
include hr

theorem old_part (hq : 0 < F.s.item q) :
    F.oldPart q = F.S.excess F.D F.B F.s.item q + signalPrice F.D F.Y q := by
  have hh := hr.affordable q hq
  have hn : 0 ≤ (∑ a ∈ F.S.tests F.D q, F.S.factor F.D F.B a q) / (F.N:ℝ)^30 :=
    div_nonneg (sum_nonneg fun _ _ => (F.S.factor_pos _ _ _ _).le) (by positivity)
  unfold oldPart
  rw [min_eq_right]
  by_contra! h
  rw [Scheme.price,min_eq_left h.le] at hh
  linarith only [hh,hn]

theorem clipped_bound (hq : 0 < F.s.item q) (x : Proposals Ω) :
    F.clipped q x + signalPrice F.D F.Y q ≤
      F.oldPart q + ∑ a ∈ F.S.tests F.D q, F.increment a x := by
  rw [hr.old_part hq,add_right_comm]
  refine add_le_add (le_trans (min_le_right _ _) ?_) le_rfl
  rw [Scheme.excess,← sum_add_distrib]
  exact sum_le_sum fun _ _ => Charges.positive_square _ _

theorem weighted_clip (hq : 0 < F.s.item q) :
    F.P.mean (fun x => F.row true q x * (F.clipped q x + signalPrice F.D F.Y q)) ≤
      F.oldPart q * F.costFactor + F.p * trialRate F.N 100 := by
  have hn : 0 ≤ F.oldPart q :=
    add_nonneg (le_min zero_le_one (sum_nonneg fun _ _ => sq_nonneg _))
      (signal_nn hr.fixed.signal _ _)
  refine (F.P.mono fun x => mul_le_mul_of_nonneg_left (hr.clipped_bound hq x)
    (hr.row_bounds true q x).1).trans ?_
  simp only [mul_add,Finset.mul_sum,Law.plus,Law.sum,Law.scale_right]
  rw [mul_comm (F.oldPart q)]
  exact add_le_add (mul_le_mul_of_nonneg_right (hr.row_mean q) hn) (hr.increment_total hq)

theorem comparison_mean (q : Item Ω) :
    F.P.mean (fun x => (∑ a ∈ F.S.tests F.D q, F.S.factor F.D F.B a q *
      F.change true q (F.S.keep F.D a q) x) / (F.N:ℝ)^30) ≤
    (∑ a ∈ F.S.tests F.D q, F.S.factor F.D F.B a q) / (F.N:ℝ)^30 * F.costFactor := by
  simp only [div_eq_mul_inv,Law.scale_right,Law.sum,Law.scale]
  conv_rhs => rw [mul_right_comm,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun a _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left
    ((hr.change_mean (F.S.sub_keep _ _ _)).2.trans F.le_costFactor)
    (F.S.factor_pos _ _ _ _).le

theorem direct_mean (i : I) (hq : 0 < F.s.item q) :
    F.P.mean (F.direct true q) ≤ (F.old i).price q * F.costFactor + F.p * trialRate F.N 100 := by
  unfold direct
  rw [Law.plus]
  refine (add_le_add (hr.comparison_mean q) (hr.weighted_clip hq)).trans_eq ?_
  change _ = F.L.prices F.S F.D F.B F.Y F.s.item q * F.costFactor + _
  unfold oldPart prices Scheme.price
  ring

theorem average (hk : (F.old i).net.Proper κ) :
    (F.old i).Average κ F.P F.costFactor (F.p * trialRate F.N 100)
      (F.row true) (F.col true) F.discount (F.direct true) :=
  ⟨hr.row_mean,hr.col_mean,hr.link_mean,fun _ hq => hr.direct_mean i (price_low i hk hq).1,
    F.rate_budget _⟩

theorem cut_mean (hk : (F.old i).net.Proper κ) :
    F.P.mean (fun x => (F.moved i true x).cost κ) ≤
      (F.old i).net.minimum * F.costFactor + rawAmount F.s i * (F.p * trialRate F.N 100) := by
  refine ((hr.average hk).cost (hr.valid i)).trans_eq ?_
  rw [hk.1.value]
  exact congrArg (fun y => _ + y * (F.p * trialRate F.N 100))
    (Limits.mass _ _ _ _ _ _ _ _)

end Ready
end RoundData

end LinearCycles.ListChoice
end
