module

public import LinearCycles.JointOffers

/-! Summing over the two possible positions of a fixed offer bounds the expected incidence from the pair constraints. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Law Allocation Real Guards Sites Tests
open scoped Classical

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V]
  {N D₂ n : ℕ}

namespace Ledger
variable (L : Ledger I T V N D₂) {i j : I} {q t : T} {k : T ⊕ V}
variable {r : ℝ} (hr : 1 ≤ r) {y : I → Bool} {S : Finset I}

theorem joint_bound (f : I × I → ℝ) (hf : ∀ u, 0 ≤ f u) (he : ∀ i j, f (i,j) = f (j,i)) (i : I) :
    through joint f i ≤ 2*∑ j, f (i,j) := by
  let A := fun u : I × I => if i = u.1 then f u else 0
  let B := fun u : I × I => if i = u.2 then f u else 0
  have ha : ∑ u, A u = ∑ j, f (i,j) := by
    rw [Fintype.sum_prod_type]
    rw [sum_comm]
    simp [A]
  have hb : ∑ u, B u = ∑ j, f (i,j) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    simpa [B] using he j i
  rw [two_mul,← ha]
  refine le_trans ?_ (le_of_eq (show ∑ u, (A u + B u) = ∑ u, A u + ∑ u, A u by
    rw [sum_add_distrib,ha,hb]))
  rw [through,sum_filter]
  refine sum_le_sum fun u _ => ?_
  simp only [A,B,joint,mem_insert,mem_singleton]
  have := hf u
  split_ifs <;> first | linarith | tauto

theorem charges (i : I) :
    ∑ j, L.charge (i,j) ≤ 2*(10^20 * partnerCap N)/contactCut N := by
  simp only [charge,← Finset.sum_div,← Finset.mul_sum]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (L.conflict_sum i) (by norm_num))
    (by unfold contactCut; positivity)

variable [DecidableEq I]

theorem pair_expected (i : I) :
    L.pairs.expected (coins I hr) i ≤
      2*(r⁻¹*(r⁻¹*(2*(10^20 * partnerCap N)/contactCut N))) := by
  let f := fun u : I × I => (independent (coins I hr)).mean (L.pairs.fee u)
  have hn (u : I × I) : 0 ≤ f u := Law.ge_zero _ (L.pairs.nn u)
  have he (i j : I) : f (i,j) = f (j,i) := by
    unfold f
    rw [L.pair_expectation,L.pair_expectation,charge,charge,L.conflict_symm]
  refine (joint_bound f hn he i).trans ?_
  simp only [f,L.pair_expectation,← Finset.mul_sum]
  have hp : 0 ≤ r⁻¹ := inv_nonneg.mpr (by linarith)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (L.charges i) hp) hp) (by norm_num)

end Ledger

end LinearCycles.Sampling
end
