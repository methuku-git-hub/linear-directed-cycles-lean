module

public import LinearCycles.PairedTour

/-! The fixed sites of every turn have been reserved. Nonconsecutive turns have disjoint sets of fixed sites. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
namespace Network
open Filter Law
variable (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀)
open Encounters Staged
variable {J₀ : ℕ} {M ω t : ℝ} (hg : γ₀ ≤ 1) (ht' : MomentRate α M ω u C t)
    (he : Exponents J₀ d D₂ F₀)
namespace PairedTour
variable {G hs hg ht'} {c₀ : ℝ} (p : G.PairedTour hs hg ht' d J₀ c₀)
open Sites Allocation
variable {i j : p.slots} {v : V}

abbrev costs (_ : G.PairedTour hs hg ht' d J₀ c₀) := turnCosts hs.ready hs.stamps
def fixed (i : p.slots) := p.costs.H (p.record i)

theorem fixed_subset (i : p.slots) : p.fixed i ⊆ p.draws.reservations := by
  intro v hv
  apply mem_union.mpr
  by_cases hh : v ∈ (initialGuard G hs hg).allSites p.draws.data.x
  · exact Or.inl hh
  obtain ⟨k,hk,hy⟩ := p.draws.data.index_allowed
    ((p.draws.data.indexed p.choices).mp (p.available i))
  refine Or.inr (mem_biUnion.mpr ⟨k,mem_univ _,?_⟩)
  refine (offer_mem p.draws.data.frozen p.draws.data.book.allow p.costs.H
    ((initialGuard G hs hg).allSites p.draws.data.x) k v (p.draws.data.y k)).mpr
      ⟨hy,⟨p.turn i,hk,?_⟩,hh⟩
  rw [Sampling.marked,p.saved]
  exact hv

def apart (i j : p.slots) := i ≠ j ∧ i ≠ finRotate _ j ∧ finRotate _ i ≠ j

theorem apart_symm (hij : p.apart i j) : p.apart j i :=
  ⟨hij.1.symm,hij.2.2.symm,hij.2.1.symm⟩

def arc (i : p.slots) := (p.order i).val.val

theorem unique_arc : Function.Injective p.arc :=
  fun _ _ h => p.order.injective (Subtype.ext (Subtype.ext h))

theorem distinct (hij : p.apart i j) : Disjoint (ends (p.turn i)) (ends (p.turn j)) := by
  refine disjoint_left.mpr fun z hz hz' => ?_
  rcases (ends_pair _ _).mp hz with h|h <;> rcases (ends_pair _ _).mp hz' with g|g
  · exact hij.1 (p.unique_arc (a₁ := i) (a₂ := j) (h.symm.trans g))
  · exact hij.2.1 (p.unique_arc (a₁ := i) (a₂ := finRotate _ j) (h.symm.trans g))
  · exact hij.2.2 (p.unique_arc (a₁ := finRotate _ i) (a₂ := j) (h.symm.trans g))
  · exact hij.1 ((finRotate p.size).injective
      (p.unique_arc (a₁ := finRotate _ i) (a₂ := finRotate _ j) (h.symm.trans g)))

theorem disjoint (hij : p.apart i j) : Disjoint (p.fixed i) (p.fixed j) :=
  p.draws.data.disjoint p.choices (p.available i) (p.available j) (p.distinct hij) (p.original i)
    (p.original j)

end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
