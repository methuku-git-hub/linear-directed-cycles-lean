module

public import LinearCycles.SignalPrice

/-! The expectation of the full signal cost is at most the activation probability times the end column cap. Use only the old price when summing the row estimates. -/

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
variable {cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)}
namespace Ready
variable (hr : F.Ready) (hk : F.GoodCuts cuts)
include hr hk
variable (hs : SignalScale F.N F.d)
include hs

theorem signal_term (q : Item Ω) (j : I) :
    F.P.mean (fun x => F.row false q x * F.priceChange cuts j x) ≤ F.p * pinCap F.N / 2 := by
  let y := signalSlope F.N F.d
  refine le_trans (b := F.P.mean fun x =>
    y * (F.row false q x * F.shift cuts j x) + (3*y^2)*(F.shift cuts j x)^2) (F.P.mono fun x => ?_) ?_
  · have hh := mul_le_mul (hr.row_bounds false q x).2
      (hr.remainder hk hs j x) (abs_nonneg _) (by norm_num)
    have hu := mul_le_mul_of_nonneg_left (le_abs_self (F.priceChange cuts j x - y*F.shift cuts j x))
      (hr.row_bounds false q x).1
    unfold y at *
    linarith only [hh,hu]
  rw [Law.plus,Law.scale,Law.scale]
  have he := mul_le_mul_of_nonneg_left (abs_le.mp (hr.covariance hk q j)).2 hr.slope_nn
  have hu := mul_le_mul_of_nonneg_left (hr.shift_second hk j) (sq_nonneg y)
  have hl := mul_le_mul_of_nonneg_left hs.linear F.trial.pos.le
  have hd := mul_le_mul_of_nonneg_left hs.square F.trial.pos.le
  unfold y at *
  linarith only [he,hu,hl,hd]

theorem signal_row (hq : 0 < F.s.item q) :
    F.P.mean (fun x => F.row false q x * F.extra cuts q x) ≤ F.p * pinCap F.N / 2 := by
  have hp := F.trial.pos
  simp only [extra,Finset.mul_sum,Law.sum]
  refine le_trans (b := ∑ j, F.tag q j * (F.p * pinCap F.N / 2)) (sum_le_sum fun j _ => ?_) ?_
  · simp only [mul_left_comm (F.row false q _) (F.tag q j),Law.scale]
    exact mul_le_mul_of_nonneg_left (hr.signal_term hk hs q j) (F.tag_nn _ _)
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by unfold pinCap; positivity) (hr.signal_le hq)

theorem signal_mean (hi : i ∈ F.s.waiting) :
    F.P.mean (F.signalCost cuts i) ≤ F.p * pinCap F.N := by
  have hp := F.trial.pos
  have hu : (∑ q ∈ (cuts i).rows, family F.s.item i q) ≤ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => hr.family_nn i q)).trans ?_
    rw [total_family]
    linarith only [(hr.amount hi).2]
  unfold signalCost
  simp only [Law.sum,Law.scale]
  refine (sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
    (hr.signal_row hk hs (price_low _ (hk i) hq).1) (hr.family_nn i q)).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hu (by unfold pinCap; positivity)).trans_eq ?_
  ring

end Ready
end RoundData

end LinearCycles.ListChoice
end
