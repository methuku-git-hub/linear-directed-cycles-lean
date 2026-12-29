module

public import LinearCycles.ProposalTotal

/-! Count the effects through all tests in both orders. A list has few tests and each test is rooted at a strong site. -/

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


structure Margin (F : RoundData I V Ω) (B₁ : ℕ) : Prop extends F.Thin where
  multiplier : F.S.inflation F.N ≤ (F.N:ℝ)^F.K
  floor : 1 ≤ F.B.unit * (F.N:ℝ)^12
  small : F.p = trialRate F.N B₁
  room : 1000*(F.K+B₁) ≤ F.d

def testCost (F : RoundData I V Ω) (q : Item Ω) (j : I) (o : Option (Ω j)) :=
  ∑ a ∈ F.S.tests F.D q, F.hCost a j o

omit [DecidableEq I] in
theorem through_tests (F : RoundData I V Ω) (g : V × V → Item Ω → ℝ) :
    (∑ a, ∑ q ∈ F.S.rows F.D a, g a q) = ∑ q, ∑ a ∈ F.S.tests F.D q, g a q := by
  simp only [rows,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter]
  exact sum_congr (by ext; simp [mem_tests]) fun _ _ => rfl

namespace Ready
variable (hr : F.Ready)
include hr

theorem h_nn (a : V × V) (j : I) (o : Option (Ω j)) : 0 ≤ F.hCost a j o :=
  sum_nonneg fun q _ => mul_nonneg (tangent_nn hr.round.board hr.round.weight _ _ _ _)
    (hr.z_nn q _ _)

theorem test_nn (q : Item Ω) (j : I) (o : Option (Ω j)) : 0 ≤ F.testCost q j o :=
  sum_nonneg fun a _ => hr.h_nn a j o

theorem h_mean (ht : F.Thin) (a : V × V) :
    ∑ j, (F.trial.law j).mean (fun o => F.hCost a j o) ≤ (F.N:ℝ)^(F.K+3)*F.p := by
  simp only [hCost,exposureSum,Law.sum,Law.scale]
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hr.z_mean ht q)
    (tangent_nn hr.round.board hr.round.weight _ _ _ _)).trans ?_
  rw [← Finset.sum_mul,← Scheme.mass,tangent_total]
  exact mul_le_of_le_one_left (mul_nonneg (by positivity) F.trial.pos.le)
    (share_range hr.round.board hr.round.weight _ _ _).2

theorem test_mean (ht : F.Thin) (q : Item Ω) :
    ∑ j, (F.trial.law j).mean (fun o => F.testCost q j o) ≤ (F.N:ℝ)^(F.K+7)*F.p := by
  simp only [testCost,Law.sum]
  rw [sum_comm]
  refine (sum_le_sum fun a _ => hr.h_mean ht a).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (count hr.round.short _ _)
    (mul_nonneg (by positivity) F.trial.pos.le)).trans_eq ?_
  rw [← mul_assoc,← pow_add,show 4+(F.K+3) = F.K+7 by omega]

theorem h_total (ht : F.Margin B₁) (j : I) (o : Option (Ω j)) :
    ∑ a, F.hCost a j o ≤ (F.N:ℝ)^(4*F.K+7) := by
  unfold hCost exposureSum
  rw [through_tests]
  refine le_trans (b := ∑ q, (F.N:ℝ)^4 * ((F.N:ℝ)^F.K * (F.s.item q * F.zCost q j o)))
    (sum_le_sum fun q _ => ?_) ?_
  · have hw := hr.round.weight q
    have hz := hr.z_nn q j o
    refine le_trans (b := ∑ _ ∈ F.S.tests F.D q,
      (F.N:ℝ)^F.K * (F.s.item q * F.zCost q j o)) (sum_le_sum fun a ha => ?_) ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((tangent_cap hr.affordable hr.round.board hr.round.weight hr.round.charge.pos ht.floor
          (mem_tests.mp ha)).trans (mul_le_mul_of_nonneg_right ht.multiplier hw)) hz
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (count hr.round.short _ _) (by positivity)
  simp only [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hr.z_total ht.toThin j o) (by positivity))
    (by positivity)).trans_eq ?_
  rw [← pow_add,← pow_add,show 4+(F.K+(3*F.K+3)) = 4*F.K+7 by omega]

theorem tests_family (ht : F.Margin B₁) (i j : I) (o : Option (Ω j)) :
    ∑ q, family F.s.item i q * F.testCost q j o ≤
      trialRate F.N (F.d/2+F.K) * (F.N:ℝ)^(4*F.K+7) := by
  have hw : 0 ≤ trialRate F.N (F.d/2+F.K) := by unfold trialRate; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr.h_total ht j o) hw)
  simp only [testCost,Finset.mul_sum]
  rw [← through_tests]
  refine sum_le_sum fun a _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (rows_in_root _ _ _)
    (fun q _ _ => hr.family_nn _ _)).trans (local_root ht.strong hw _ _)) (hr.h_nn _ _ _)

end Ready
end RoundData

end LinearCycles.ListChoice
end
