module

public import LinearCycles.SignalShares

/-! Transfer the centered change estimate through the exponential and through the row multiplier of the second cost. -/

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
variable {H : Finset V} {o : Option (Ω j)} {W : Item Ω → ℝ}
variable {B₁ : ℕ}
variable {cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)}


def signalEffect (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (i j : I) (o : Option (Ω j)) :=
  3*F.closeWeight i j o + 6*F.N * ∑ l, F.portion cuts i l * F.shiftCost cuts l j o

namespace Ready
variable (hr : F.Ready) (hk : F.GoodCuts cuts) (hs : SignalScale F.N F.d)
include hr hk hs

theorem price_jump (l : I) : FromRest (F.priceChange cuts l)
    (fun j o => 2 * (F.N * F.shiftCost cuts l j o)) := by
  intro j x o
  have hu (y : Proposals Ω) : signalSlope F.N F.d * F.shift cuts l y ≤ 1/2 :=
    (le_abs_self _).trans ((hr.argument hk hs l y).trans (by linarith only [fee_le F.L.large]))
  have hn := hr.shift_cost_nn cuts l j o
  have he := hr.shift_jump hk l j x o
  have hh := mul_le_mul_of_nonneg_right (hs.slow.trans hr.end_count_le) hn
  dsimp only [priceChange]
  rw [sub_sub_sub_cancel_right,abs_sub_le_iff]
  constructor
  · refine exp_movement (hu _) (by positivity) ?_
    rw [← mul_sub]
    exact le_trans (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp he).1 hr.slope_nn) hh
  refine exp_movement (hu _) (by positivity) ?_
  rw [← mul_sub]
  exact le_trans (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp he).2 hr.slope_nn) hh

theorem extra_jump (q : Item Ω) : FromRest (F.extra cuts q)
    (fun j o => 2 * F.N * ∑ l, F.tag q l * F.shiftCost cuts l j o) := by
  intro j x o
  dsimp only [extra]
  rw [← sum_sub_distrib,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  exact (Charges.changes_by (F.tag_nn q l) (hr.price_jump hk hs l j x o)).trans_eq (by ring)

theorem line_jump (hq : 0 < F.s.item q) :
    FromRest (fun x => F.row false q x * F.extra cuts q x)
      (fun j o => 3*Law.flag (F.S.closeOffer F.D q j) o +
        6*F.N * ∑ l, F.tag q l * F.shiftCost cuts l j o) := by
  intro j x o
  let y := Function.update x j o
  let z := Function.update x j none
  refine (abs_sub_le _ (F.row false q z * F.extra cuts q y) _).trans (add_le_add ?_ ?_)
  · rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((hr.extra_small hk hs hq y).trans
      (by linarith only [fee_le F.L.large]))).trans
      (hard_jump hr.round.geo.order Subset.rfl (hr.round.toPrepared.full_floor q) j x o)
  exact (Charges.changes_by (hr.row_bounds false q z).1 (hr.extra_jump hk hs q j x o)).trans
    ((mul_le_mul_of_nonneg_right (hr.row_bounds false q z).2
      ((abs_nonneg _).trans (hr.extra_jump hk hs q j x o))).trans_eq (by ring))

theorem signal_cost_jump (i : I) : FromRest (F.signalCost cuts i) (F.signalEffect cuts i) := by
  intro j x o
  unfold signalCost signalEffect
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q hq =>
    Charges.changes_by (hr.family_nn i q)
      (hr.line_jump hk hs (price_low i (hk i) hq).1 j x o)).trans ?_)
  simp only [mul_add,sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [closeWeight,Finset.mul_sum]
    refine le_trans (b := ∑ q ∈ (cuts i).rows, 3 * (family F.s.item i q *
      Law.flag (F.S.closeOffer F.D q j) o)) (sum_le_sum fun q _ => le_of_eq (by ring)) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ =>
      mul_nonneg (by norm_num) (mul_nonneg (hr.family_nn i q) (by unfold Law.flag; split <;> norm_num))
  unfold portion
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

end Ready
end RoundData

end LinearCycles.ListChoice
end
