module

public import LinearCycles.PackedCenter
public import LinearCycles.RunReach

/-! Assign list indices by counting the preceding long constituents. This distinguishes multiple occurrences with equal recorded data. -/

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
open Sampling.Returns Cuts Extraction
variable {p}
namespace Packing
variable (w : p.Packing) {l : s.Index (p.record i)}

def preceding (a : List s.Constituent) := (a.filterMap Constituent.core).length

theorem preceding_append (a c : List s.Constituent) :
    preceding (a ++ c) = preceding a + preceding c := by
  simp only [preceding,List.filterMap_append,List.length_append]

theorem preceding_cons (b : s.Core) (j : s.lastCut b.idx) (c : List s.Constituent) :
    preceding (.exterior b j :: c) = preceding c + 1 := by
  simp [preceding,Constituent.core]

theorem part_index {b : s.Core} {j : s.lastCut b.idx} {a c : List s.Constituent}
    (hh : s.turn.parts (p.record i) = a ++ .exterior b j :: c) :
    ∃ l : s.Index (p.record i), l.val = preceding a ∧ p.family i l = b := by
  have he : s.cores (p.record i) = a.filterMap Constituent.core ++ b::c.filterMap Constituent.core := by
    simp [cores,hh,Constituent.core]
  have hl : preceding a < (s.cores (p.record i)).length := by
    rw [he,List.length_append,List.length_cons]
    unfold preceding
    omega
  refine ⟨⟨_,hl⟩,rfl,?_⟩
  change (s.cores (p.record i))[preceding a] = b
  simp [he,preceding,List.getElem_append_right]

theorem count_at (v : V) (a c : List s.Constituent) (z : s.Constituent) :
    (s.census v z).seen ≤ (count (s.census v) (a ++ z::c)).seen := by
  rw [count_append,show z::c = [z] ++ c from rfl,count_append,count_one]
  exact (Counts.left_seen _ _).trans (Counts.right_seen _ _)

end Packing
end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
