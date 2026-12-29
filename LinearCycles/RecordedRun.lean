module

public import LinearCycles.PackedTour
public import LinearCycles.ItineraryRun

/-! The actual sampled turns have joining endpoints and each contains a long constituent of maximum length. -/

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
variable {s} {v v' : V}
open Guards Cuts Extraction Encounters Sampling.Returns

def segment : s.Constituent → Digraph V
  | .short i _ z => fun x y =>
    (wholePaths ht e s.p s.w (len i.val) (cutWindow B (len i.val))).value x y z ≠ 0
  | .tail z => fun x y => (tailPaths ht e s.p s.w s.tail_pos).value x y z ≠ 0
  | .exterior b j => fun x y => b.entry = x ∧ b.exit j = y

def longestPart : s.Constituent → Prop
  | .exterior b _ => b.R = s.size
  | _ => False

variable (s)

theorem cut_runs (i : s.Length) : (s.drawCut i).Runs segment := by
  unfold drawCut
  split
  next h =>
    refine Itinerary.runs_single (R := segment (s := s)) ((s.family i).paths (s.fit i))
      (fun z => Constituent.exterior ⟨i,h,z.2.1,z.2.2⟩ z.1) ?_
    intro x y z hz
    let b := (⟨i,h,z.2.1,z.2.2⟩ : s.Core)
    exact (s.family i).fixed_ends (s.fit i) hz b.canonical_mem
  next h =>
    exact Itinerary.runs_single (wholePaths ht e s.p s.w (len i.val) (cutWindow B (len i.val)))
      (Constituent.short i h) (fun _ _ _ hz => hz)

theorem turn_runs : s.turn.Runs segment := by
  have hf : (Itinerary.first s.chosen s.drawCut).Runs segment := by
    intro a b z hz
    exact s.cut_runs z.1 a b z.2 (right_ne_zero_of_mul hz)
  have ht : s.drawTail.Runs segment :=
    Itinerary.runs_single (tailPaths ht e s.p s.w s.tail_pos) Constituent.tail (fun _ _ _ hz => hz)
  exact ((hf.append (s.cut_runs ⟨s.idx,s.chosen.selected⟩)).append ht).passage

theorem compulsory : s.turn.Contains longestPart := by
  let i : s.Length := ⟨s.idx,s.chosen.selected⟩
  have hh : (s.drawCut i).Contains longestPart := by
    rw [drawCut,dite_eq_left (show s.long (len i.val) from s.long_last)]
    intro z
    exact ⟨_,List.mem_singleton_self _,rfl⟩
  exact ((hh.right (Itinerary.first s.chosen s.drawCut)).left s.drawTail).passage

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

def junction (i : p.slots) := Tests.endpoint (p.arc i) (Sampling.choices p.draws.data.x (p.arc i))

theorem trace (i : p.slots) :
    Run segment (s.turn.parts (p.record i)) (p.junction i) (p.junction (p.succSlot i)) := by
  have hh := (record_support s.turn.paths G.rates G.frame G.exclude _ p.draws.data.first.support
    (p.original i)).2
  exact s.turn_runs _ _ _ hh.ne'

end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
