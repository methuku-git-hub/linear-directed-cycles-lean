module

public import LinearCycles.CoreLevels

/-! The actual middle segment supplies the level and cost inequalities, for any disjoint positive list choice. -/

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

theorem central (hn : 10000*s.p.cutoff ≤ s.size) (j₀ : s.lastCut (p.family i l).idx)
    (hz : Constituent.exterior (p.family i l) j₀ ∈ s.turn.parts (p.record i))
    (hR : (p.family i l).R = s.size) :
    (w.labels he).Center w.threshold i l.val (s.size/4) s.p.cutoff
      (fun v => s.census v (.exterior (p.family i l) j₀))
      ((p.family i l).retainedLevels j₀ (w.pick i l)) := by
  let b := p.family i l
  have ho := w.supported i l
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro v k ⟨a,ha,hr,rfl,rfl⟩
    exact w.part_visit he a (le_trans (Nat.succ_pos _) ha) (hr.trans_le (Nat.sub_le _ _)) j₀ hz
  · rintro v k ⟨a,_,_,_,rfl⟩
    exact b.level_bound _ _
  · exact fun _ _ _ => b.retained_repeat ho
  · intro v
    change 1 ≤ if s.far b.entry (b.exit j₀) then (1:ℝ) else 0
    exact (ite_eq_left (b.full_gap j₀ hR hn ho)).ge
  · rintro v k ⟨a,_,hr,rfl,rfl⟩ hk
    have hf := b.level_front (a := a) hn ho (hr.trans_le (Nat.sub_le _ _)) hk
    simp only [census,Returns.probe]
    exact (ite_eq_left hf).ge
  · rintro v k ⟨a,_,_,rfl,rfl⟩ hk
    have hf := b.level_back (a := a) j₀ hR hn ho hk
    simp only [census,Returns.probe]
    exact (ite_eq_left hf).ge

end Packing
end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
