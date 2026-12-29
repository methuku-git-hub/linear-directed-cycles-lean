module

public import LinearCycles.OfferRate
public import LinearCycles.ActiveOffer
public import LinearCycles.ConflictRisk
public import LinearCycles.ActiveRules

/-! One allocation on the offer variables. The expected incidence through each variable is at most a millionth of its activation probability. -/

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

def tests (a : OrderScale N D₂ n) := L.pairs.plus (L.products a.reserve.pos n)

theorem tests_rank : (L.tests a).rank (n+2) := by
  apply Rules.plus_rank
  · exact fun i => (L.pair_rank i).trans (by omega)
  exact fun i => (L.product_rank a.reserve.pos n i).trans (by omega)

theorem tests_read : (L.tests a).reads id :=
  Rules.plus_reads _ _ L.pair_reads (L.product_reads a.reserve.pos n)

variable [DecidableEq I] (he : r⁻¹*degreeScale N = offerSize N)

include he

theorem product_expected (i : I) : (L.products a.reserve.pos n).expected (coins I hr) i ≤ r⁻¹/10^7 := by
  refine le_trans ?_ (a.product_risk hr)
  refine product_risk unit (coins I hr) unit L.active L.active_dep (fun _ _ h => h)
    a.floor_pos a.order_pos (by unfold siteLimit; positivity) L.active_nn ?_ ?_ n
  · intro k
    simp_rw [L.active_mean hr]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (L.weight_column k)
      (inv_nonneg.mpr (by linarith))).trans (a.mean he)
  have ht (k : T ⊕ V) :
      through unit (fun j => (independent (coins I hr)).mean (L.active j k)) i =
        r⁻¹*L.weight i k := by
    simp [through,unit,sum_filter,L.active_mean hr]
  simp_rw [ht]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (L.weight_total i) (inv_nonneg.mpr (by linarith))

theorem tests_expected (i : I) :
    (L.tests a).expected (coins I hr) i ≤ r⁻¹/10^6 := by
  rw [tests,Rules.plus_expected]
  have hu := (L.pair_expected hr i).trans (a.pair_risk hr he)
  linarith only [hu,L.product_expected hr a he i,inv_nonneg.mpr (by linarith : 0 ≤ r)]

end Ledger

end LinearCycles.Sampling
end
