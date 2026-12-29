module

public import LinearCycles.RuleLocations
public import LinearCycles.SoundOffers

/-! Once impossible constraints are discarded, two variables used by the same constraint are at distance at most sixty base radii. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Law Allocation Real Guards Sites Tests
open scoped Classical

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V]
  {N D₂ n : ℕ}

namespace Ledger
variable (L : Ledger I T V N D₂) {i j : I} {q t : T} {k : T ⊕ V}
  {r : ℝ} {u : ℕ} {X : Digraph V} {o : I → V} {anchor : T ⊕ V → V}
  {y : I → Bool} (a : OrderScale N D₂ n)

variable {L}
variable (h : L.Located X u o anchor)

include h in
theorem Located.test_span (p : (L.tests a).Id) (hp : (L.tests a).fee p y ≠ 0) :
    ∃ v, ∀ j ∈ (L.tests a).uses p, ReachWithin (undirected X) (30*u) (o j) v := by
  rcases p with p|p
  · exact h.pair_span p hp
  exact h.product_span a p hp

variable [DecidableEq I] (hr : 1 ≤ r)

include h in
theorem Located.span (p : (L.enforced hr a).Id)
    (hi : i ∈ (L.enforced hr a).uses p) (hj : j ∈ (L.enforced hr a).uses p) :
    ReachWithin (undirected X) (60*u) (o i) (o j) := by
  change i ∈ if (L.tests a).possible (coins I hr) p then (L.tests a).uses p else ∅ at hi
  change j ∈ if (L.tests a).possible (coins I hr) p then (L.tests a).uses p else ∅ at hj
  by_cases he : (L.tests a).possible (coins I hr) p
  · rw [ite_eq_left he] at hi hj
    obtain ⟨z,_,hf⟩ := he
    obtain ⟨v,hv⟩ := h.test_span a p hf
    exact ((hv i hi).trans (reverse_underlying (hv j hj))).mono (by omega)
  simp [he] at hi

variable (L)
theorem enforced_read : (L.enforced hr a).reads id :=
  Rules.discard_reads _ _ (L.tests_read a)

theorem enforced_rank : (L.enforced hr a).rank (n+2) :=
  Rules.discard_rank _ _ (L.tests_rank a)

end Ledger

end LinearCycles.Sampling
end
