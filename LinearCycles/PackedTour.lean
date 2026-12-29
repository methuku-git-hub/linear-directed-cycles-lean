module

public import LinearCycles.CentralLevels
public import LinearCycles.ReturnProtection

/-! The list choice needed for the final walk. Each actual unreserved visit has a unique owner, indexed by the turn and the occurrence of the core within it. -/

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
open Sampling.Returns

def freeAt (b : s.Core) (o : b.words) (v : V) :=
  Guards.visits b.sites v o ∧ v ∉ b.sites.reserved s.size

structure Packing (p : G.PairedTour hs hg ht' d J₀ c₀) where
  pick : ∀ i : p.slots, ∀ l : s.Index (p.record i), (p.family i l).words
  live : ∀ i l, 0 < p.mass i l (pick i l)
  unique : ∀ i j l k v, freeAt (p.family i l) (pick i l) v →
    freeAt (p.family j k) (pick j k) v → i = j ∧ l.val = k.val

variable {p}

theorem together (h : ¬p.apart i j) : i = j ∨ finRotate p.size i = j ∨ finRotate p.size j = i := by
  unfold apart at h
  grind

theorem paid_fixed {z : s.Constituent} (hz : z ∈ s.turn.parts (p.record i)) (hv : v ∈ z.stamps) :
    v ∈ p.fixed i :=
  (fixed_iff hs.ready hs.stamps _ _).mpr ⟨z,hz,hv⟩

namespace Packing
variable (w : p.Packing)

theorem positive (i : p.slots) (l : s.Index (p.record i)) :
    0 < (p.family i l).sites.start s.size D₂ (w.pick i l) :=
  p.draws.starts ((w.live i l).trans_le (p.mass_bounds _ _ _).2)

theorem supported (i : p.slots) (l : s.Index (p.record i)) :
    (p.family i l).sites.law.mass (w.pick i l) ≠ 0 :=
  p.draws.carries ((w.live i l).trans_le (p.mass_bounds _ _ _).2)

def owner (i : p.slots) (k : ℕ) (v : V) :=
  ∃ l : s.Index (p.record i), l.val = k ∧ freeAt (p.family i l) (w.pick i l) v

include he

theorem compatible (l : s.Index (p.record i)) (hv : freeAt (p.family i l) (w.pick i l) v)
    (hj : v ∈ p.fixed j) : i = j ∨ finRotate p.size i = j ∨ finRotate p.size j = i := by
  apply together (p := p)
  intro hij
  rcases (p.family i l).sites.site_split s.size D₂ v with hh|hh|hh
  · exact hv.2 hh
  · exact p.no_conflict _ (w.live i l) hij hh hv.1 hj
  exact p.mass_avoid he l (w.live i l) hv.1 hh j hj

def labels (he : Exponents J₀ d D₂ F₀) (w : p.Packing) : Labels V p.size where
  fixed i v := v ∈ p.fixed i
  chosen := w.owner
  unique := by
    rintro i j k a v ⟨l,rfl,hl⟩ ⟨l',rfl,hl'⟩
    exact w.unique _ _ _ _ _ hl hl'
  separate := fun i j _ hi hj => together (p := p) (fun hij =>
    disjoint_left.mp (p.disjoint hij) hi hj)
  avoids := by
    rintro i j k v ⟨l,_,hl⟩ hj
    exact w.compatible he l hl hj

end Packing
end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
