module

public import LinearCycles.SoundOffers

/-! All turns allowed by surviving offers obey the order bounds even when the same turn is allowed more than once. -/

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
variable (a : OrderScale N D₂ n)

def eligible (S : Finset I) := S.biUnion L.allow

theorem eligible_pool (S : Finset I) : L.eligible S ⊆ L.pool := by
  intro q hq
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hq
  exact L.allowed i h

theorem eligible_pair (h : L.Sound S) (hq : q ∈ L.eligible S) (ht : t ∈ L.eligible S) :
    L.value t (.inl q) < contactCut N := by
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hq
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp ht
  exact (L.conflict_ge hi' hj').trans_lt (h.1 i hi j hj)

theorem eligible_total (h : L.Sound S) (k : T ⊕ V) :
    ∑ q ∈ L.eligible S, L.value q k < orderCap N := by
  refine lt_of_le_of_lt ?_ (h.2 k)
  have he (i : I) : L.weight i k =
      ∑ q, if q ∈ L.allow i then L.value q k else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,weight]
  simp_rw [he]
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (L.eligible S)) ?_)
  · refine sum_le_sum fun q hq => ?_
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hq
    have hn (j : I) (_ : j ∈ S) : 0 ≤ if q ∈ L.allow j then L.value q k else 0 := by
      split; exact L.nn _ _; exact le_rfl
    exact (ite_eq_left hi').symm.trans_le (single_le_sum hn hi)
  exact fun q _ _ => sum_nonneg fun _ _ => by split; exact L.nn _ _; exact le_rfl

theorem enforced_expected [DecidableEq I] (he : r⁻¹*degreeScale N = offerSize N) (i : I) :
    (L.enforced hr a).expected (coins I hr) i ≤ r⁻¹/10^6 := by
  rw [enforced,Rules.discard_expected]
  exact L.tests_expected hr a he i

end Ledger

end LinearCycles.Sampling
end
