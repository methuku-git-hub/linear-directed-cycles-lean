module

public import LinearCycles.PremiumEffects

/-! For second columns use optimality of the old cut in the mean, and the fee times the incident mass for a fixed proposal. -/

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


def colCost (F : RoundData I V Ω) (i : I) (κ : Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (j : I) (o : Option (Ω j)) :=
  ∑ q, (F.old i).net.altCol κ (.inr q) * F.globalCost q j o

namespace Ready
variable (hr : F.Ready)
include hr

theorem col_nn (i : I) (κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)) (j : I) (o : Option (Ω j)) :
    0 ≤ F.colCost i κ j o :=
  sum_nonneg fun _ _ => mul_nonneg (Charges.alt_nn (hr.valid i) κ _) (hr.global_nn _ _ _)

theorem global_mean (ht : F.Thin) (q : Item Ω) :
    ∑ j, (F.trial.law j).mean (fun o => F.globalCost q j o) ≤ (F.N:ℝ)^(5*F.K+1)*F.p := by
  simp only [globalCost,Law.plus,sum_add_distrib]
  refine (add_le_add (hr.z_mean ht q) (hr.e_mean q.1)).trans ?_
  rw [← add_mul,pow_succ _ (5*F.K)]
  refine mul_le_mul_of_nonneg_right ?_ F.trial.pos.le
  have hh := ht.high
  have he : (F.N:ℝ)^(F.K+3) ≤ (F.N:ℝ)^(5*F.K) := pow_le_pow_right₀ F.L.large (by omega)
  linarith only [he,show 0 ≤ (F.N:ℝ)^(5*F.K) by positivity,mul_le_mul_of_nonneg_left hr.round.charge.four
    (show 0 ≤ (F.N:ℝ)^(5*F.K) by positivity)]

theorem col_cost_mean (ht : F.Thin) (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ) :
    ∑ j, (F.trial.law j).mean (fun o => F.colCost i κ j o) ≤ (F.N:ℝ)^(5*F.K+1)*F.p := by
  simp only [colCost,Law.sum,Law.scale]
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hr.global_mean ht q)
    (Charges.alt_nn (hr.valid i) κ _)).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) F.trial.pos.le) ?_
  have hd := (Charges.alt_sum (hr.valid i) hk.1).trans (hr.minimum_le hi)
  rw [Fintype.sum_sum_type] at hd
  have hh : 0 ≤ ∑ q, (F.old i).net.altCol κ (.inl q) :=
    sum_nonneg fun _ _ => Charges.alt_nn (hr.valid i) κ _
  linarith only [hd,hh]

theorem e_weight (ht : F.Margin B₁) (j : I) (o : Option (Ω j)) :
    ∑ q, F.s.item q * F.eCost q.1 j o ≤ 2*(F.N:ℝ)^(5*F.K+4*B₁+4) := by
  rw [← combine]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr.e_total ht j o) zero_le_two)
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => le_trans ?_ (mul_le_mul_of_nonneg_right (hr.whole i)
    (hr.e_nn i j o))
  rw [← total_family,Finset.sum_mul]
  exact (sum_congr rfl fun q _ => by by_cases h : q.1 = i <;> simp [family,h]).le

theorem global_total (ht : F.Margin B₁) (j : I) (o : Option (Ω j)) :
    ∑ q, F.s.item q * F.globalCost q j o ≤ 3*(F.N:ℝ)^(5*F.K+4*B₁+4) := by
  simp only [globalCost,mul_add,sum_add_distrib]
  have hh := (hr.z_total ht.toThin j o).trans
    (pow_le_pow_right₀ F.L.large (show 3*F.K+3 ≤ 5*F.K+4*B₁+4 by omega))
  linarith only [hh,hr.e_weight ht j o]

theorem col_peak (ht : F.Margin B₁) (hf : F.L.fee = trialRate F.N (F.d/4))
    (hk : (F.old i).net.Proper κ) (j : I) (o : Option (Ω j)) :
    F.colCost i κ j o ≤ trialRate F.N (F.d/5+10) := by
  have hu : 0 ≤ priceScale F.N F.K := by unfold priceScale; positivity
  have hh : 0 ≤ F.L.fee := F.L.nonneg
  refine le_trans (b := F.L.fee * (2*priceScale F.N F.K) *
    ∑ q, F.s.item q * F.globalCost q j o) ?_ ?_
  · rw [Finset.mul_sum]
    refine sum_le_sum fun q _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans (Charges.alt_le hk.1 _) ?_) (hr.global_nn _ _ _)
    change F.L.fee * (F.Γ q.1 * F.s.item q) ≤ _
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hr.round.weight _)) hh
    have h₁ : 1 ≤ priceScale F.N F.K := one_le_pow₀ F.L.large
    exact (hr.round.pins.premium_range _ _ hu _ _).2.trans (by linarith only [h₁])
  refine (mul_le_mul_of_nonneg_left (hr.global_total ht j o) (by positivity)).trans ?_
  rw [hf,priceScale]
  have hd := ht.room
  have hw := ht.high
  refine le_trans ?_ (rate_gap (d := F.d/4) (b := 5*F.K+(5*F.K+4*B₁+4))
    hr.round.charge.four (by omega))
  rw [pow_add _ (5*F.K)]
  have hn : 0 ≤ trialRate F.N (F.d/4) := by unfold trialRate; positivity
  linarith only [show 0 ≤ trialRate F.N (F.d/4)*(F.N:ℝ)^(5*F.K)*(F.N:ℝ)^(5*F.K+4*B₁+4)
    by positivity]

end Ready
end RoundData

end LinearCycles.ListChoice
end
