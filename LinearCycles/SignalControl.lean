module

public import LinearCycles.SignalEffects

/-! The total and the maximum of the signal shares serve different purposes. The former controls expected changes, the latter controls the weak bills of a fixed offer. -/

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

namespace Ready
variable (hr : F.Ready) (hk : F.GoodCuts cuts)
include hr hk

theorem portion_mean (ht : F.Thin) (i : I) :
    (∑ j, (F.trial.law j).mean (fun o => ∑ l, F.portion cuts i l * F.shiftCost cuts l j o)) ≤
      2*((F.N:ℝ)^(5*F.K+16)*F.p) := by
  simp only [Law.sum,Law.scale]
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  refine (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hr.shift_cost_mean hk ht l)
    (hr.portion_nn cuts i l)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hr.portion_sum hk i) (mul_nonneg (by positivity) F.trial.pos.le)

theorem signal_effect_mean (ht : F.Thin) (hi : i ∈ F.s.waiting) :
    ∑ j, (F.trial.law j).mean (fun o => F.signalEffect cuts i j o) ≤ (F.N:ℝ)^(5*F.K+20)*F.p := by
  have hp := F.trial.pos.le
  have hc := (hr.close_mean_sum hi).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((reach_le ht).trans
      (pow_le_pow_right₀ F.L.large (show F.K+2 ≤ 5*F.K+17 by omega))) hp) zero_le_two)
  simp only [signalEffect,Law.plus,Law.scale,sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num))
    (mul_le_mul_of_nonneg_left (hr.portion_mean hk ht i) (by positivity))).trans ?_
  refine le_trans ?_ (power_step (m := 5*F.K+17) hr.round.charge.four hp
    (by norm_num : (18:ℝ) ≤ 4^3) (by omega))
  rw [show 5*F.K+17 = 5*F.K+16+1 by rfl,pow_succ _ (5*F.K+16)]
  exact le_of_eq (by ring)

theorem portion_bills (ht : F.Thin) (hp : F.Prices) (i j : I) (o : Option (Ω j)) :
    ∑ l, F.portion cuts i l * F.weakBill l j o ≤ (F.N:ℝ)^2 * trialRate F.N (F.d/5) := by
  have hh := (rate_anti (N := F.N) F.L.large (show F.d/5 ≤ F.d/2 by omega))
  refine (sum_le_sum fun l _ => mul_le_mul_of_nonneg_right
    ((hr.portion_peak ht hp hk i l).trans hh) (hr.bill_nn l j o)).trans ?_
  rw [← Finset.mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_right (hr.all_bills j o) (by unfold trialRate; positivity)

theorem portion_effect (ht : F.Margin B₁) (hp : F.Prices) (i j : I) (o : Option (Ω j)) :
    (∑ l, F.portion cuts i l * F.shiftCost cuts l j o) ≤
      2 * trialRate F.N (F.d/5) + 166*F.N*((F.N:ℝ)^2 * trialRate F.N (F.d/5)) := by
  refine (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hr.shift_peak hk ht hp.fee l j o)
    (hr.portion_nn cuts i l)).trans ?_
  simp only [mul_add,sum_add_distrib]
  rw [← Finset.sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_right (hr.portion_sum hk i)
    (by unfold trialRate; positivity)) ?_
  simp only [mul_left_comm (F.portion cuts i _) (166 * (F.N:ℝ)),← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hr.portion_bills hk ht.toThin hp i j o) (by positivity)

theorem signal_effect_peak (ht : F.Margin B₁) (hp : F.Prices) (i j : I) (o : Option (Ω j)) :
    F.signalEffect cuts i j o ≤ trialRate F.N (F.d/6) := by
  have hh := ht.high
  have hd := ht.deep
  have hc := (hr.close_peak ht.toThin i j o).trans
    (rate_anti F.L.large (show F.d/5 ≤ F.d/5+10 by omega))
  refine (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left (hr.portion_effect hk ht hp i j o)
      (by positivity : 0 ≤ 6*(F.N:ℝ)))).trans ?_
  refine le_trans ?_ (rate_step (d := F.d/5) (m := 4) hr.round.charge.four
    (by norm_num : (1011:ℝ) ≤ 4^5) (by omega))
  have h₁ : 1 ≤ (F.N:ℝ)^4 := one_le_pow₀ F.L.large
  have h₂ : (F.N:ℝ) ≤ (F.N:ℝ)^4 := le_self_pow₀ F.L.large (by decide)
  have hn : 0 ≤ trialRate F.N (F.d/5) := by unfold trialRate; positivity
  linarith only [mul_le_mul_of_nonneg_right h₁ hn,mul_le_mul_of_nonneg_right h₂ hn]

end Ready
end RoundData

end LinearCycles.ListChoice
end
