module

public import LinearCycles.NextRound

/-! The three contributions to the effect of a single proposal, summed over proposal laws for a fixed list. -/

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

abbrev zCost (F : RoundData I V Ω) := F.S.sensitivity F.D F.T F.N
abbrev weakBill (F : RoundData I V Ω) := F.D.weakPay F.T
abbrev hCost (F : RoundData I V Ω) := F.S.exposureSum F.D F.B F.s.item F.T F.N

namespace Ready
variable (hr : F.Ready)
include hr

theorem whole (i : I) : rawAmount F.s i ≤ 2 := by
  by_cases hi : i ∈ F.s.waiting
  · linarith only [(hr.amount hi).2]
  simp [rawAmount,F.s.gone _ hi]

theorem bill_nn (i j : I) (o : Option (Ω j)) : 0 ≤ F.weakBill i j o :=
  hr.round.pins.bill_nn _ _ _ _

theorem bill_mean (i : I) :
    ∑ j, (F.trial.law j).mean (F.weakBill i j) ≤ F.p * F.N :=
  (F.trial.weak_mean hr.round.pins (fun v => (hr.round.load v).trans hr.round.rate) i).trans
    (mul_le_mul_of_nonneg_left (by
      have he : 0 ≤ endCount F.N := by unfold endCount; positivity
      linarith only [hr.round.charge.load,he]) F.trial.pos.le)

theorem recip : (allowance F.N)⁻¹ ≤ (F.N:ℝ) := by
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le
    (inv_pos.mpr hr.round.charge.pos) hr.round.charge.allowance_lower

theorem weak_mean (q : Item Ω) :
    ∑ j, (F.trial.law j).mean (Law.flag (weakOffer F.D q j)) ≤ (F.N:ℝ)^2 * F.p := by
  refine le_trans (b := ∑ j, (F.trial.law j).mean
    (fun a => ∑ z ∈ F.D.foot q, F.D.seen z j a))
    (sum_le_sum fun j _ => (F.trial.law j).mono fun a => ?_) ?_
  · rw [Law.flag]
    split
    next he =>
      obtain ⟨z,hz,ht,_⟩ := he
      refine le_trans ?_ (single_le_sum (f := fun w => F.D.seen w j a)
        (fun w _ => F.D.seen_nn w j a) hz)
      simp [seen,ht]
    exact sum_nonneg fun z _ => F.D.seen_nn z j a
  simp only [Law.sum]
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ F.D.foot q, F.p) (sum_le_sum fun z _ => ?_) ?_
  · rw [← sum_mean F.trial.law (F.D.seen z)]
    exact (F.D.mean_visit F.trial.law z).le.trans ((hr.round.load z).trans hr.round.rate)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hr.round.short.length _ _) F.trial.pos.le

theorem z_nn (q : Item Ω) (j : I) (o : Option (Ω j)) : 0 ≤ F.zCost q j o :=
  (movement_range hr.round.pins hr.round.charge.pos F.S q j o).1.trans
    (movement_range hr.round.pins hr.round.charge.pos F.S q j o).2

omit hr [Fintype I] [DecidableEq I] [Fintype V] in
theorem rel_bound (F : RoundData I V Ω) (q : Item Ω) (j : I) (o : Option (Ω j)) :
    Law.flag (F.S.relevant F.D q j) o ≤ Law.flag (F.S.closeOffer F.D q j) o +
      Law.flag (weakOffer F.D q j) o := by
  unfold Law.flag relevant
  split_ifs <;> norm_num
  tauto

omit hr [Fintype V] in
theorem self_mean (F : RoundData I V Ω) (i : I) :
    (∑ j, (F.trial.law j).mean (fun o => if j = i ∧ o ≠ none then 1 else 0)) ≤ F.p := by
  rw [sum_eq_single i]
  · refine le_trans (b := (F.trial.law i).prob (fun a => a ≠ none)) ?_ ?_
    · refine (F.trial.law i).mono fun a => ?_
      by_cases ha : a = none <;> simp [ha]
    rw [F.trial.active_prob]
    split <;> [exact le_rfl; exact F.trial.pos.le]
  · intro j _ hj
    simp [hj,Law.mean_const]
  simp

theorem z_mean (ht : F.Thin) (q : Item Ω) :
    ∑ j, (F.trial.law j).mean (fun o => F.zCost q j o) ≤ (F.N:ℝ)^(F.K+3) * F.p := by
  have hu := sum_le_sum (s := univ) fun j _ => (F.trial.law j).mono (rel_bound F q j)
  simp only [Law.plus,sum_add_distrib] at hu
  simp only [zCost,Scheme.sensitivity,movement,div_eq_mul_inv,Law.plus,Law.scale_right,
    sum_add_distrib,← Finset.sum_mul]
  have hb : 0 ≤ (allowance F.N)⁻¹ := by unfold allowance; positivity
  have hp := F.trial.pos
  refine (add_le_add (add_le_add (hu.trans (add_le_add (hr.close_mean q) (hr.weak_mean q)))
    (mul_le_mul (hr.bill_mean q.1) hr.recip hb (by positivity))) (self_mean F q.1)).trans ?_
  have he : F.reach ≤ (F.N:ℝ)^(F.K+2) := by
    rw [pow_add,mul_comm _ ((F.N:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left ht.growth (by positivity)
  have h₂ : (F.N:ℝ)^2 ≤ (F.N:ℝ)^(F.K+2) := pow_le_pow_right₀ F.L.large (by omega)
  have h₃ : 1 ≤ (F.N:ℝ)^(F.K+2) := one_le_pow₀ F.L.large
  rw [show F.K+3 = F.K+2+1 by rfl,pow_succ _ (F.K+2)]
  have hh := mul_le_mul_of_nonneg_left hr.round.charge.four (show 0 ≤ (F.N:ℝ)^(F.K+2) by positivity)
  refine le_trans (b := (F.reach+(F.N:ℝ)^2+(F.N:ℝ)^2+1)*F.p) (by ring_nf; exact le_rfl) ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he,h₂,h₃,hh]) hp.le

end Ready
end RoundData

end LinearCycles.ListChoice
end
