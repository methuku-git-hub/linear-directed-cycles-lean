module

public import LinearCycles.UnfitCount
public import LinearCycles.ProductScale

/-! Per-turn and per-site loads of an offer. Nonzero loads have an explicit common lower bound. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Law Allocation Real Guards Sites Tests
open scoped Classical

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V]
  {N D₂ n : ℕ}

def offerFloor (N D₂ : ℕ) := cutoff N D₂ * cutoff N D₂
def orderCap (N : ℕ) := (N:ℝ)^(-(3:ℝ)/1000)
def columnCap (N : ℕ) := degreeScale N * residualCap N

structure Ledger (I T V : Type) [Fintype I] [Fintype T] [Fintype V] (N D₂ : ℕ) where
  pool : Finset T
  allow : I → Finset T
  value : T → (T ⊕ V) → ℝ
  allowed : ∀ i, allow i ⊆ pool
  size : ∀ i, (allow i).card ≤ 10^10
  count : ∀ q, (univ.filter (fun i => q ∈ allow i)).card ≤ 10^10
  nn : ∀ q k, 0 ≤ value q k
  upper : ∀ q k, value q k ≤ contactCut N
  lower : ∀ q k, value q k ≠ 0 → offerFloor N D₂ ≤ value q k
  column : ∀ k, (∑ q ∈ pool, value q k) ≤ columnCap N
  total : ∀ q ∈ pool, (∑ k, value q k) ≤ 2*degreeScale N
  pair : ∀ q ∈ pool, (∑ t ∈ pool, value t (.inl q)) ≤ partnerCap N
  symm : ∀ q ∈ pool, ∀ t ∈ pool, value q (.inl t) = value t (.inl q)
  same : ∀ i, ∀ q ∈ allow i, ∀ t ∈ allow i, value q (.inl t) = 0

namespace Ledger
variable (L : Ledger I T V N D₂) {i j : I} {q t : T} {k : T ⊕ V}

def weight (i : I) (k : T ⊕ V) := ∑ q ∈ L.allow i, L.value q k

theorem weight_nn (i : I) (k : T ⊕ V) : 0 ≤ L.weight i k :=
  sum_nonneg fun q _ => L.nn q k

theorem weight_le (i : I) (k : T ⊕ V) : L.weight i k ≤ 10^10 * contactCut N := by
  refine (sum_le_sum fun q _ => L.upper q k).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast L.size i) (by unfold contactCut; positivity)

theorem weight_floor (h : L.weight i k ≠ 0) : offerFloor N D₂ ≤ L.weight i k := by
  obtain ⟨q,hq,he⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (L.lower q k he).trans (single_le_sum (fun t _ => L.nn t k) hq)

theorem weight_total (i : I) : ∑ k, L.weight i k ≤ 10^10*(2*degreeScale N) := by
  unfold weight
  rw [sum_comm]
  refine (sum_le_sum (fun q hq => L.total q (L.allowed i hq))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast L.size i) (by unfold degreeScale; positivity)

end Ledger

end LinearCycles.Sampling
end
