module

public import LinearCycles.PackedTour

/-! A supported slot of a selected word is either in the recorded exterior or in a core. The bulk exclusions and retained probability threshold give the required payment whenever its vertex is fixed. -/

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

abbrev threshold (_ : p.Packing) := cutoff s.size (3*D₂)

theorem threshold_pos : 0 < w.threshold := by
  have hn := s.size_two
  have : 0 < s.size := by omega
  unfold threshold cutoff
  positivity

theorem fixed_visit {P : ℕ → Prop} {x : ℝ} (hv : v ∈ p.fixed i) (hx : w.threshold ≤ x) :
    (w.labels he).Visit w.threshold i P v x := ⟨.inl hv,fun _ _ => hx⟩

theorem core_visit (a : Place s.p) (ha : a ∈ (p.family i l).sites.slots)
    (j₀ : s.lastCut (p.family i l).idx)
    (hz : Constituent.exterior (p.family i l) j₀ ∈ s.turn.parts (p.record i)) :
    let v := (p.family i l).sites.visit (w.pick i l) a
    (w.labels he).Visit w.threshold i (· = l.val) v ((p.family i l).frequency v) := by
  let b := p.family i l
  let o := w.pick i l
  let v := b.sites.visit o a
  have hv : Guards.visits b.sites v o := ⟨a,ha,rfl⟩
  constructor
  · by_cases hr : v ∈ b.sites.reserved s.size
    · exact .inl (paid_fixed hz ((Constituent.exterior_mem b j₀ v).mpr (.inr hr)))
    exact .inr ⟨l.val,rfl,l,rfl,hv,hr⟩
  intro j hj
  exact b.frequent_slot (w.positive i l) ha (fun hb => p.mass_avoid he l (w.live i l) hv hb j hj)

theorem part_visit (a : Place s.p) (ha : 1 ≤ a.1) (hr : a.1 < (p.family i l).R)
    (j₀ : s.lastCut (p.family i l).idx)
    (hz : Constituent.exterior (p.family i l) j₀ ∈ s.turn.parts (p.record i)) :
    let b := p.family i l
    let v := coreMap ht e b.frame (w.pick i l) a
    (w.labels he).Visit w.threshold i (· = l.val) v (b.frequency v) := by
  let b := p.family i l
  by_cases hx : a ∈ b.sites.slots
  · exact w.core_visit he a hx j₀ hz
  have hh := (b.supported (w.supported i l)).1
  exact w.fixed_visit he (paid_fixed hz (b.outer_stamp hh hr hx j₀))
    ((s.cutoff_unit _).trans_eq (b.outer_frequency hh ha hr hx).symm)

end Packing
end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
