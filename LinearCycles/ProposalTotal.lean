module

public import LinearCycles.ProposalMean

/-! Reverse the list incidence count. Weak effects are charged to one family at a time, then to the column sums of the end budgets. -/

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
namespace Ready
variable (hr : F.Ready)
include hr

theorem all_bills (j : I) (o : Option (Ω j)) :
    ∑ i, F.weakBill i j o ≤ (F.N:ℝ)^2 := by
  unfold weakBill weakPay Lists.bill
  rw [sum_comm]
  have hh : ((F.D.offered j o).card:ℝ) ≤ (F.N:ℝ)^2 := by
    cases o
    · simp [no_offer]
    exact hr.round.short.length _ _
  refine le_trans (b := ∑ _ ∈ F.D.offered j o, (1:ℝ)) (sum_le_sum fun v _ => ?_) (by simpa using hh)
  refine le_trans ?_ ((hr.round.pins.column v).trans hr.round.charge.cap)
  exact sum_le_sum fun i _ => by split <;> [exact le_rfl;exact hr.round.pins.nn _ _]

omit hr [Fintype V] in
theorem combine (F : RoundData I V Ω) (g : Item Ω → ℝ) :
    (∑ i, ∑ q, family F.s.item i q * g q) = ∑ q, F.s.item q * g q := by
  rw [sum_comm]
  simp [family]

theorem pay_family (i j : I) (o : Option (Ω j)) :
    ∑ q, family F.s.item i q * F.S.movement F.D F.T F.N q j o ≤
      F.closeWeight i j o + 3 * F.N * F.weakBill i j o := by
  have hw := hr.bill_nn i j o
  have ha : (∑ q, family F.s.item i q * (F.weakBill q.1 j o / allowance F.N)) =
      rawAmount F.s i * (F.weakBill i j o / allowance F.N) := by
    rw [← total_family,Finset.sum_mul]
    exact sum_congr rfl fun q _ => by by_cases h : q.1 = i <;> simp [family,h]
  simp only [movement,mul_add,sum_add_distrib]
  rw [ha]
  have hu : (∑ q, family F.s.item i q * Law.flag (F.S.relevant F.D q j) o) ≤
      F.closeWeight i j o + F.weakBill i j o := by
    refine le_trans ?_ (add_le_add (le_refl _) (hr.weak_cost i j o))
    rw [closeWeight,← sum_add_distrib]
    refine sum_le_sum fun q _ => le_trans (mul_le_mul_of_nonneg_left (rel_bound F q j o)
      (hr.family_nn _ _)) ?_
    simp [mul_add,Law.flag]
  have ht : 0 ≤ (allowance F.N)⁻¹ := by unfold allowance; positivity
  rw [div_eq_mul_inv]
  have he := mul_le_mul (hr.whole i)
    (mul_le_mul_of_nonneg_left hr.recip hw) (mul_nonneg hw ht) (by norm_num)
  have hh : 1 ≤ (F.N:ℝ) := F.L.large
  linarith only [hu,he,mul_le_mul_of_nonneg_right hh hw]

omit hr [Fintype I] [DecidableEq I] [Fintype V] in
theorem reach_le (ht : F.Thin) : F.reach ≤ (F.N:ℝ)^(F.K+2) := by
  rw [pow_add,mul_comm _ ((F.N:ℝ)^2)]
  exact mul_le_mul_of_nonneg_left ht.growth (by positivity)

theorem z_total (ht : F.Thin) (j : I) (o : Option (Ω j)) :
    ∑ q, F.s.item q * F.zCost q j o ≤ (F.N:ℝ)^(3*F.K+3) := by
  have ha := sum_le_sum (s := univ) fun i _ => hr.pay_family i j o
  rw [combine,sum_add_distrib,← Finset.mul_sum] at ha
  unfold closeWeight at ha
  rw [combine] at ha
  refine le_trans (b := (∑ q, F.s.item q * F.S.movement F.D F.T F.N q j o) +
    ∑ q, family F.s.item j q) ?_ ?_
  · rw [← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    simp only [zCost,Scheme.sensitivity,mul_add,family]
    by_cases h : j = q.1
    · simp only [h,↓reduceIte,true_and]
      split <;> simp [hr.round.weight]
    simp [h,Ne.symm h]
  rw [total_family]
  refine (add_le_add (ha.trans (add_le_add ((hr.close_all j o).trans
    (mul_le_mul_of_nonneg_right (reach_le ht) (by positivity)))
    (mul_le_mul_of_nonneg_left (hr.all_bills j o) (by positivity)))) (hr.whole j)).trans ?_
  have hk := ht.high
  have hn := hr.round.charge.four
  rw [← pow_add,show F.K+2+2*F.K = 3*F.K+2 by omega,show 3*F.K+3 = 3*F.K+2+1 by rfl,
    pow_succ _ (3*F.K+2)]
  have he : 4*(F.N:ℝ)^3 ≤ (F.N:ℝ)^(3*F.K+2) := by
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ F.L.large (by omega)
  have he' : (4:ℝ)^3 ≤ (F.N:ℝ)^3 := pow_le_pow_left₀ (by norm_num) hn _
  linarith only [he,he',mul_le_mul_of_nonneg_left hn (show 0 ≤ (F.N:ℝ)^(3*F.K+2) by positivity)]

end Ready
end RoundData

end LinearCycles.ListChoice
end
