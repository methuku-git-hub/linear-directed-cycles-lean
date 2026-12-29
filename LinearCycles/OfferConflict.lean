module

public import LinearCycles.OfferLedger

/-! Charge each pair of offers by total clipped contact, counting every allowed pair. The sum paid through a fixed offer is small. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Law Allocation Real Guards Sites Tests
open scoped Classical

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V]
  {N D₂ n : ℕ}

namespace Ledger
variable (L : Ledger I T V N D₂) {i j : I} {q t : T} {k : T ⊕ V}

theorem spread (k : T ⊕ V) :
    ∑ i, L.weight i k ≤ 10^10 * ∑ q ∈ L.pool, L.value q k := by
  have he (i : I) : L.weight i k =
      ∑ q ∈ L.pool, if q ∈ L.allow i then L.value q k else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (L.allowed i),weight]
  simp_rw [he]
  rw [sum_comm,Finset.mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast L.count q) (L.nn q k)

theorem weight_column (k : T ⊕ V) : ∑ i, L.weight i k ≤ 10^10*columnCap N :=
  (L.spread k).trans (mul_le_mul_of_nonneg_left (L.column k) (by norm_num))

def conflict (i j : I) := ∑ q ∈ L.allow i, L.weight j (.inl q)

theorem conflict_symm (i j : I) : L.conflict i j = L.conflict j i := by
  unfold conflict weight
  rw [sum_comm]
  exact sum_congr rfl fun t ht => sum_congr rfl fun q hq =>
    L.symm t (L.allowed j ht) q (L.allowed i hq)

theorem conflict_self (i : I) : L.conflict i i = 0 :=
  sum_eq_zero fun q hq => sum_eq_zero fun t ht => L.same i t ht q hq

theorem conflict_nn (i j : I) : 0 ≤ L.conflict i j :=
  sum_nonneg fun q _ => L.weight_nn j (.inl q)

theorem conflict_sum (i : I) : ∑ j, L.conflict i j ≤ 10^20 * partnerCap N := by
  unfold conflict
  rw [sum_comm]
  refine (sum_le_sum (fun q hq => (L.spread (.inl q)).trans
    (mul_le_mul_of_nonneg_left (L.pair q (L.allowed i hq)) (by norm_num)))).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold partnerCap degreeScale partnerRate; positivity)
  have hh : ((L.allow i).card : ℝ) ≤ 10^10 := by exact_mod_cast L.size i
  linarith

theorem conflict_ge (hq : q ∈ L.allow i) (ht : t ∈ L.allow j) :
    L.value t (.inl q) ≤ L.conflict i j :=
  (single_le_sum (fun u _ => L.nn u (.inl q)) ht).trans
    (single_le_sum (fun u _ => L.weight_nn j (.inl u)) hq)

end Ledger

end LinearCycles.Sampling
end
