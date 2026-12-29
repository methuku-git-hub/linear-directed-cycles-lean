module

public import LinearCycles.SideLink

/-! Splice the chosen words into all constituent occurrences of a turn, assigning increasing levels only on the compulsory long segment. -/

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
variable {x y : V} {U W Y : List s.Constituent} {A : Levels V} {k : ℕ}

variable (hn : 10000*s.p.cutoff ≤ s.size)
include hn

theorem split_link {j₀ : s.lastCut (p.family i l).idx}
    (heq : s.turn.parts (p.record i) = U ++ Constituent.exterior (p.family i l) j₀ :: Y)
    (hl : l.val = preceding U) (hR : (p.family i l).R = s.size) :
    ∃ A : Levels V, A.link X (p.junction i) (p.junction (p.succSlot i)) ∧
      (w.labels he).Certified w.threshold i (s.size/4) s.p.cutoff
        (fun v => count (s.census v) (s.turn.parts (p.record i))) A := by
  let z := Constituent.exterior (p.family i l) j₀
  let M := fun v => s.census v z
  let P := fun v => count (s.census v) U
  let Q := fun v => count (s.census v) Y
  let B₀ := (p.family i l).retainedLevels j₀ (w.pick i l)
  let A := (w.labels he).band w.threshold i l.val (s.size/4) P Q B₀
  have hz : z ∈ s.turn.parts (p.record i) := by rw [heq]; simp [z]
  have hc := w.central he hn j₀ hz hR
  refine ⟨A,?_,?_⟩
  · have hr := p.trace i
    rw [heq] at hr
    obtain ⟨x,hx,y,⟨rfl,rfl⟩,hy⟩ := run_append.mp hr
    have hm : A.link X (p.family i l).entry ((p.family i l).exit j₀) :=
      ((p.family i l).retained_link j₀ (w.supported i l)).mono fun _ _ hv => Or.inr (Or.inl hv)
    refine hm.extend ?_ ?_
    · refine w.side_link he (i := i) (U := []) (Y := z::Y) (k := 0) heq hx ?_
      intro v hv
      exact .inl ⟨rfl,hv.mono (fun a ha => by rw [hl]; simpa [preceding] using ha.2) le_rfl⟩
    · refine w.side_link he (i := i) (U := U ++ [z]) (Y := []) (k := s.size/4) ?_ hy ?_
      · simp only [heq,z,List.append_nil,List.append_assoc,List.singleton_append]
      intro v hv
      refine Or.inr (.inr ⟨rfl,hv.mono (fun a ha => ?_) le_rfl⟩)
      have h₁ := ha.1
      rw [preceding_append,show preceding [z] = 1 from rfl] at h₁
      omega
  have ht : (fun v => count (s.census v) (s.turn.parts (p.record i))) = Labels.total P M Q := by
    funext v
    rw [heq,count_append,show Constituent.exterior (p.family i l) j₀ :: Y = [z] ++ Y from rfl,
      count_append,count_one]
    rfl
  rw [ht]
  exact hc.certify w.threshold_pos.le P Q

theorem link (i : p.slots) :
    ∃ A : Levels V, A.link X (p.junction i) (p.junction (p.succSlot i)) ∧
      (w.labels he).Certified w.threshold i (s.size/4) s.p.cutoff
        (fun v => count (s.census v) (s.turn.parts (p.record i))) A := by
  obtain ⟨z,hz,hR⟩ := s.compulsory (p.record i)
  cases z with
  | short | tail => contradiction
  | exterior b j =>
    obtain ⟨a,c,hh⟩ := List.mem_iff_append.mp hz
    obtain ⟨l,hl,rfl⟩ := part_index hh
    exact w.split_link he hn hh hl hR

end Packing
end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
