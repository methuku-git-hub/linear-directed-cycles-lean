module

public import LinearCycles.ValueEffects

/-! Explicit powers for the mean and the maximum of the single-proposal change of the hard cost. -/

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

variable {N m d : ℕ} {p : ℝ}

theorem power_step (hn : 4 ≤ (N:ℝ)) (hp : 0 ≤ p) (hu : u ≤ (4:ℝ)^n)
    (hm : m+n ≤ k) : u*((N:ℝ)^m*p) ≤ (N:ℝ)^k*p := by
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hp
  refine (mul_le_mul_of_nonneg_right (hu.trans (pow_le_pow_left₀ (by norm_num) hn n))
    (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hn]) (by omega)

theorem rate_step (hn : 4 ≤ (N:ℝ)) (hu : u ≤ (4:ℝ)^n)
    (hm : m+n+k ≤ d) : u*((N:ℝ)^m*trialRate N d) ≤ trialRate N k := by
  have hh : 0 < (N:ℝ) := by linarith only [hn]
  rw [trialRate,trialRate,← mul_div_assoc,mul_one,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_assoc,← pow_add]
  refine (mul_le_mul_of_nonneg_right (hu.trans (pow_le_pow_left₀ (by norm_num) hn n))
    (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hn]) (by omega)

theorem rate_step' (hn : 4 ≤ (N:ℝ)) (hu : u ≤ (4:ℝ)^n) (hm : n+k ≤ d) :
    u*trialRate N d ≤ trialRate N k := by
  simpa using rate_step (m := 0) hn hu (by simpa using hm : 0+n+k ≤ d)

namespace Ready
variable (hr : F.Ready)
include hr

theorem test_weight_mean (ht : F.Thin) (i : I) :
    ∑ j, (F.trial.law j).mean (fun o => F.testWeight i j o) ≤ 2*((F.N:ℝ)^(F.K+7)*F.p) := by
  simp only [testWeight,Law.sum,Law.scale]
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hr.test_mean ht q)
    (hr.family_nn i q)).trans ?_
  rw [← Finset.sum_mul,total_family]
  exact mul_le_mul_of_nonneg_right (hr.whole i) (mul_nonneg (by positivity) F.trial.pos.le)

theorem value_mean (ht : F.Thin) (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ) :
    ∑ j, (F.trial.law j).mean (fun o => F.valueCost i κ j o) ≤ (F.N:ℝ)^(5*F.K+12)*F.p := by
  have hp := F.trial.pos.le
  have hh := ht.high
  have he : (F.N:ℝ)^(F.K+7) ≤ (F.N:ℝ)^(5*F.K+7) := pow_le_pow_right₀ F.L.large (by omega)
  have hc := (hr.close_mean_sum hi).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((reach_le ht).trans
      (pow_le_pow_right₀ F.L.large (show F.K+2 ≤ 5*F.K+7 by omega))) hp) zero_le_two)
  have ha := (hr.test_weight_mean ht i).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hp) zero_le_two)
  have hb := (hr.col_cost_mean ht hi hk).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ F.L.large (show 5*F.K+1 ≤ 5*F.K+7 by omega)) hp)
  refine le_trans ?_ (power_step (m := 5*F.K+7) hr.round.charge.four hp
    (by norm_num : (240:ℝ) ≤ 4^5) (by omega))
  simp only [valueCost,Law.plus,Law.scale,sum_add_distrib,← Finset.mul_sum]
  linarith only [hc,ha,hb]

theorem close_peak (ht : F.Thin) (i j : I) (o : Option (Ω j)) :
    F.closeWeight i j o ≤ trialRate F.N (F.d/5+10) := by
  have hh := ht.high
  have hd := ht.deep
  have hw : 0 ≤ trialRate F.N (F.d/2+F.K) := by unfold trialRate; positivity
  refine (hr.close_family ht.strong hw i j o).trans
    ((mul_le_mul_of_nonneg_right (reach_le ht) hw).trans ?_)
  simpa only [one_mul] using rate_step (m := F.K+2) (d := F.d/2+F.K) (k := F.d/5+10)
    hr.round.charge.four (by norm_num : (1:ℝ) ≤ 4^0) (by omega)

theorem value_peak (ht : F.Margin B₁) (hf : F.L.fee = trialRate F.N (F.d/4))
    (hk : (F.old i).net.Proper κ) (j : I) (o : Option (Ω j)) :
    F.valueCost i κ j o ≤ trialRate F.N (F.d/5+5) := by
  have hh := ht.high
  have hd := ht.deep
  have ha : F.testWeight i j o ≤ trialRate F.N (F.d/5+10) := by
    refine (hr.tests_family ht i j o).trans ?_
    rw [mul_comm]
    simpa only [one_mul] using rate_step (m := 4*F.K+7) (d := F.d/2+F.K) (k := F.d/5+10)
      hr.round.charge.four (by norm_num : (1:ℝ) ≤ 4^0) (by omega)
  refine le_trans ?_ (rate_step' (d := F.d/5+10) hr.round.charge.four
    (by norm_num : (138:ℝ) ≤ 4^5) (by omega))
  unfold valueCost
  linarith only [ha,hr.close_peak ht.toThin i j o,hr.col_peak ht hf hk j o]

end Ready
end RoundData

end LinearCycles.ListChoice
end
