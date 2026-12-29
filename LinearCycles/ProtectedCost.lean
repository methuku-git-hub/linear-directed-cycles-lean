module

public import LinearCycles.PackedVisit
public import LinearCycles.LevelCycle

/-! At every vertex a safe turn satisfies the cost bounds relative to both neighbors, including the join between the final and first turns. -/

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

def censusTurn (p : G.PairedTour hs hg ht' d J₀ c₀) (i : p.slots) (v : V) :=
  count (s.census v) (s.turn.parts (p.record i))

theorem at_join (p : G.PairedTour hs hg ht' d J₀ c₀) (i : p.slots) (v : V) :
    ((p.censusTurn i v).add (p.censusTurn (p.succSlot i) v)).cost ≤ p.pairCost i := by
  unfold censusTurn pairCost returnCost costAt
  simp_rw [count_append]
  exact single_le_sum (f := fun v => ((count (s.census v) (s.turn.parts (p.record i))).add
    (count (s.census v) (s.turn.parts (p.record (p.succSlot i))))).cost)
    (fun _ _ => Counts.cost_nn _) (mem_univ v)

theorem step_ne (h₄ : 4 ≤ p.size) (i : p.slots) : i ≠ p.succSlot i := by
  intro h
  exact p.distinct_outer h₄ i (congrArg p.arc (h.trans (congrArg p.succSlot h)))

namespace Packing
variable (w : p.Packing)
variable {A : p.slots → Levels V}
    (hA : ∀ i, (w.labels he).Certified w.threshold i (s.size/4) s.p.cutoff (p.censusTurn i) (A i))
include hA

theorem separated : Separated (fun i => (A i).vertices) :=
  fun i j _ hv hv' => (hA i).near (hA j) hv hv'

theorem safe_levels (h₄ : 4 ≤ p.size) (hi : i ∈ p.safe) :
    (A i).Protected (A ((finRotate p.size).symm i)).vertices
      (A (finRotate p.size i)).vertices (s.size/4) s.p.cutoff := by
  let j := (finRotate p.size).symm i
  have hj : p.succSlot j = i := Equiv.apply_symm_apply _ _
  refine (hA i).protected_levels w.threshold_pos.le (hA j) (hA (p.succSlot i))
    ((p.step_ne h₄ j).trans_eq hj) (p.step_ne h₄ i) ?_ ?_
  · intro v
    have hc := (p.at_join j v).trans_lt (p.safe_in (i := j) (hj.symm ▸ hi))
    rw [hj] at hc
    exact hc
  exact fun v => (p.at_join i v).trans_lt (p.safe_out hi)

end Packing
end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
