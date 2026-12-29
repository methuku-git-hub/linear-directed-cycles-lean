module

public import LinearCycles.PriceSupport
public import LinearCycles.PaymentRange
public import LinearCycles.FirstBlock
public import LinearCycles.NetworkLists

/-! On a supported turn each charged core lies close to the turn. Around any supported site of that core we can read all reservations from nearby arc coordinates, independently of the seed coordinates. -/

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
open Law Region

def nearSites (v : V) := around X (24*s.size^4) v
def nearCoords (v : V) := region X (s.size^4) location {v}
def arcCoords (v : V) := (s.nearCoords v).filter fun i => ∃ j, i = Sum.inl j
def seedCoords (v : V) := (s.nearCoords v).filter fun i => ∃ q, i = Sum.inr q

theorem apart_coords (v : V) : Disjoint (s.seedCoords v) (s.arcCoords v) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨q,hq⟩ := (mem_filter.mp hi).2
  obtain ⟨j,hj⟩ := (mem_filter.mp hj).2
  exact Sum.inr_ne_inl (hq.symm.trans hj)

variable {s}
theorem Core.housed (b : s.Core) (hv : b.sites.site v ≠ 0) :
    Housed b.sites (s.nearSites v) := by
  intro w hw
  refine mem_around.mpr (((reverse_underlying (b.site_near hv)).trans (b.site_near hw)).mono ?_)
  have := s.longest.range
  unfold radius
  omega

theorem visit_range {z : s.turn.Ω} {x y : V} (hz : s.turn.paths.value x y z ≠ 0)
    (i : s.Index z) (hv : (s.atIndex z i).sites.site v ≠ 0) :
    ReachWithin (undirected X) (12*s.size^4) x v := by
  have hm : s.atIndex z i ∈ s.cores z := List.get_mem _ i
  obtain ⟨t,ht,hc⟩ := List.mem_filterMap.mp hm
  exact (s.turn_range x y z hz).2 _ ht _ (.inr ⟨_,hc,hv⟩)

namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1) (hr : ReserveScale s.size)
    (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)

include G in
theorem site_volume (v : V) : ((s.nearSites v).card:ℝ) ≤ exp ((s.size:ℝ)^7) :=
  G.diffuse.ball_size ht v _ (by omega)

theorem arc_window (v : V) :
    (G.firstGuard hg hr (turnCosts a h)).withinSites (s.arcCoords v) (s.nearSites v) := by
  intro x hx i w hw hr'
  cases i with
  | inr q => exact (notMem_empty w hr').elim
  | inl j =>
    have hh := G.flagged_near a h hx (j := j) (v := w) hr'
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,v,mem_singleton_self _,?_⟩,j,rfl⟩
    exact ((mem_around.mp hw).trans (reverse_underlying hh)).mono (by omega)

theorem seed_order {J₀ : ℕ} (he : Exponents J₀ d D₂ F₀) :
    ∃ J : ℕ → Coordinate V, Stage (G.firstGuard hg hr (turnCosts a h)) s.p J
      (Fintype.card (Coordinate V)) F₀ D₂ ∧ rightBlock J := by
  let : Nonempty (Arc V) := ⟨(e,e)⟩
  obtain ⟨J,hf,hi,ho⟩ := right_first (Arc V) (Turn V)
  exact ⟨J,⟨hf,hi,a.last.toWindowScale,hr.first_le,he.limits.2.2.1⟩,ho⟩


end Network
end Selection

end LinearCycles.Pieces
end
