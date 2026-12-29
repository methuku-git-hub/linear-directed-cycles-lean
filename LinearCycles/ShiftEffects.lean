module

public import LinearCycles.ValueControl

/-! Centering cancels in a single-coordinate change. Frozen signals have zero sensitivity, and all other weak effects are paid by the end budget. -/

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


def shiftCost (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (i j : I) (o : Option (Ω j)) :=
  if i ∈ F.s.waiting ∧ ¬ F.frozen i then
    2*F.valueCost i (cuts i) j o + 166*F.N*F.weakBill i j o
  else 0

namespace Ready
variable (hr : F.Ready)
include hr

theorem max_jump (i : I) : FromRest (F.maximum i) (F.weakBill i) := by
  intro j x o
  have he := F.D.exposure_change F.T i j x o
  have hn := hr.bill_nn i j o
  unfold maximum
  rw [abs_le]
  unfold weakBill at hn ⊢
  constructor <;> simp only [min_def] <;> split_ifs <;> linarith

theorem fees_jump (i : I) :
    FromRest (F.fees i) (fun j o => 4 * F.weakBill i j o) := by
  intro j x o
  have ha : 0 < allowance F.N := by have := hr.round.charge.pos; unfold allowance; positivity
  have hu : (F.N:ℝ)^(-(2:ℝ)/1000) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos F.L.large (by norm_num)
  rw [fees,fees,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 3*allowance F.N by positivity),
    abs_mul ((F.N:ℝ)^(-(2:ℝ)/1000)),
    abs_of_nonneg (show 0 ≤ (F.N:ℝ)^(-(2:ℝ)/1000) by positivity)]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mixing_change hr.round.pins hr.round.charge.pos i j x o) (by positivity))
      (mul_le_mul hu (hr.max_jump i j x o) (abs_nonneg _) zero_le_one)).trans_eq ?_
  dsimp only [weakBill]
  field_simp
  ring

theorem shift_cost_nn (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)) (i j : I)
    (o : Option (Ω j)) : 0 ≤ F.shiftCost cuts i j o := by
  unfold shiftCost
  split
  · have hh := hr.bill_nn i j o
    have hc := hr.value_cost_nn i (cuts i) j o
    positivity
  exact le_rfl

variable (hk : F.GoodCuts cuts)
include hk

theorem shift_jump (i : I) : FromRest (F.shift cuts i) (F.shiftCost cuts i) := by
  intro j x o
  unfold shift shiftCost
  split
  next h =>
    have ha := hr.hard_cost_jump h.1 (hk i) j x o
    have hb := hr.mixed_cost_jump h.1 (hk i) j x o
    have hc := hr.fees_jump i j x o
    have hd := mul_le_mul_of_nonneg_right (show 1 ≤ (F.N:ℝ) from F.L.large) (hr.bill_nn i j o)
    rw [sub_sub_sub_cancel_right,difference,difference,sub_sub_sub_comm,estimate,estimate,
      add_sub_add_comm]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [ha,hb,hc,hd]
  simp

theorem shift_peak (ht : F.Margin B₁) (hf : F.L.fee = trialRate F.N (F.d/4))
    (i j : I) (o : Option (Ω j)) :
    F.shiftCost cuts i j o ≤ trialRate F.N (F.d/5) + 166*F.N*F.weakBill i j o := by
  unfold shiftCost
  split
  · exact add_le_add (le_trans (mul_le_mul_of_nonneg_left (hr.value_peak ht hf (hk i) j o)
      zero_le_two) (rate_step' hr.round.charge.four (by norm_num : (2:ℝ) ≤ 4^5) (by omega))) le_rfl
  have := hr.bill_nn i j o
  unfold trialRate
  positivity

theorem shift_cost_mean (ht : F.Thin) (i : I) :
    ∑ j, (F.trial.law j).mean (fun o => F.shiftCost cuts i j o) ≤ (F.N:ℝ)^(5*F.K+16)*F.p := by
  have hp := F.trial.pos
  by_cases hi : i ∈ F.s.waiting ∧ ¬ F.frozen i
  · simp only [shiftCost,ite_eq_left hi,Law.plus,Law.scale,sum_add_distrib,← Finset.mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hr.value_mean ht hi.1 (hk i)) zero_le_two)
      (mul_le_mul_of_nonneg_left (hr.bill_mean i) (by positivity))).trans ?_
    refine le_trans ?_ (power_step (m := 5*F.K+12) hr.round.charge.four hp.le
      (by norm_num : (168:ℝ) ≤ 4^4) (by omega))
    have he : (F.N:ℝ)^2 ≤ (F.N:ℝ)^(5*F.K+12) := pow_le_pow_right₀ F.L.large (by omega)
    linarith only [mul_le_mul_of_nonneg_right he hp.le]
  simp only [shiftCost,ite_eq_right hi,Law.mean_const,sum_const_zero]
  positivity

end Ready
end RoundData

end LinearCycles.ListChoice
end
