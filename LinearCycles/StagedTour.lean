module

public import LinearCycles.StageOffers

/-! Every choice of a matching at each center gives an eligible Euler tour of the required order in the balanced auxiliary graph. -/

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
namespace Staged
open Equiv
variable {G hs} (m : G.Staged hs) (j : V → Fin (options s.size))

abbrev table := G.board (turnCosts hs.ready hs.stamps) m.x m.wiring
abbrev book := G.ledger hs.ready hs.stamps m.wiring hs.products m.first
abbrev picked := m.assigned.matching.selected j m.table
abbrev eligible := m.book.eligible (m.picked j)
abbrev kept := m.assigned.matching.kept

theorem used (i : ↥m.table) (hi : i ∈ m.picked j) : m.y i = true :=
  m.assigned.offered i (m.assigned.matching.selected_sub j _ i hi)

theorem sound : m.book.Sound (m.picked j) :=
  m.assigned.sound _ fun i hi => m.assigned.matching.selected_sub j _ i hi

theorem size :
    arcRate γ₀ s.size * Nat.card V / 2 ≤ (Fintype.card ↥m.kept:ℝ) ∧
    (Fintype.card ↥m.kept:ℝ) ≤ 3 * arcRate γ₀ s.size * Nat.card V :=
  ⟨m.assigned.matching.completion.lower,m.assigned.matching.completion.upper⟩

theorem tour :
    ∃ e : Fin (Fintype.card ↥m.kept) ≃ ↥m.kept, ∀ i,
      start (e (finRotate _ i)).val = finish (e i).val ∧
      Tests.pair ((e i).val,(e (finRotate _ i)).val) ∈ m.eligible j := by
  obtain ⟨e,he⟩ := m.assigned.matching.tour j m.assigned.subset m.order
  refine ⟨e,fun i => ⟨(he i).1,?_⟩⟩
  have hh := (he i).2
  simp only [eligible,Ledger.eligible,mem_biUnion] at hh ⊢
  exact hh

end Staged


end Network
end Selection

end LinearCycles.Pieces
end
