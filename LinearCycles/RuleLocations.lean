module

public import LinearCycles.OfferRules

/-! Every positive pair or product test has a common nearby location for all its variables. -/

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

structure Located (X : Digraph V) (u : ℕ) (o : I → V) (anchor : T ⊕ V → V) : Prop where
  at_offer : ∀ i, ∀ q ∈ L.allow i, anchor (.inl q) = o i
  range : ∀ i, ∀ q ∈ L.allow i, ∀ k, L.value q k ≠ 0 →
    ReachWithin (undirected X) (30*u) (o i) (anchor k)

variable {L}
variable (h : L.Located X u o anchor)
include h

theorem Located.by_weight (he : L.weight i k ≠ 0) :
    ReachWithin (undirected X) (30*u) (o i) (anchor k) := by
  obtain ⟨q,hq,hh⟩ := exists_ne_zero_of_sum_ne_zero he
  exact h.range i q hq k hh

theorem Located.pair_span (p : I × I) (hp : L.pairs.fee p y ≠ 0) :
    ∃ v, ∀ j ∈ joint p, ReachWithin (undirected X) (30*u) (o j) v := by
  have hc : L.conflict p.1 p.2 ≠ 0 := by
    intro he
    apply hp
    simp [pairs,charge,he]
  obtain ⟨q,hq,hh⟩ := exists_ne_zero_of_sum_ne_zero hc
  refine ⟨o p.1,fun j hj => ?_⟩
  rcases mem_insert.mp hj with rfl|he
  · exact .refl _ _
  rw [mem_singleton.mp he,← h.at_offer p.1 q hq]
  exact h.by_weight hh

theorem Located.product_span (p : Fin (n+1) → I)
    (hp : (L.products a.reserve.pos n).fee p y ≠ 0) :
    ∃ v, ∀ j ∈ footprint unit p, ReachWithin (undirected X) (30*u) (o j) v := by
  change productTest unit L.active n (offerFloor N D₂) (orderCap N) p y ≠ 0 at hp
  obtain ⟨k,_,hh⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hp)
  have hv : ∀ j, L.active (p j) k y ≠ 0 := by
    change ticket unit (fun i => L.active i k y) univ p ≠ 0 at hh
    unfold ticket at hh
    split at hh
    · exact fun j => prod_ne_zero_iff.mp hh j (mem_univ _)
    contradiction
  refine ⟨anchor k,fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := (at_tuple _ _ _).mp hi
  rw [mem_singleton.mp hj]
  exact h.by_weight (fun he => hv j (by simp [active,he]))

end Ledger

end LinearCycles.Sampling
end
