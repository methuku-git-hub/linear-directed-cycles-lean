module

public import LinearCycles.StagedTour
public import LinearCycles.StagedAlternative

/-! Both order bounds and disjointness on four distinct arcs hold on the eligible set for each choice of the matching indices. -/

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
variable {G hs} (m : G.Staged hs) (j : V → Fin (options s.size))

theorem contact {q t : Turn V} (hq : q ∈ m.eligible j) (ht : t ∈ m.eligible j) :
    G.meeting (turnCosts hs.ready hs.stamps) m.x q t < contactCut s.size :=
  (G.eligible_meet hs.ready hs.stamps hs.products m.wiring m.first (m.sound j) hq ht).1

theorem contact_sum {t : Turn V} (ht : t ∈ m.eligible j) :
    ∑ q ∈ m.eligible j, G.meeting (turnCosts hs.ready hs.stamps) m.x q t < orderCap s.size :=
  G.eligible_contacts hs.ready hs.stamps hs.products m.wiring m.first (m.sound j) ht

theorem charge_sum (v : V) :
    ∑ q ∈ m.eligible j, G.siteLoad (turnCosts hs.ready hs.stamps) D₂ m.x q v < orderCap s.size :=
  G.eligible_site hs.ready hs.stamps hs.products m.wiring m.first (m.sound j) m.scales.middle v

theorem disjoint {q t : Turn V} (hq : q ∈ m.eligible j) (ht : t ∈ m.eligible j)
    (hne : Disjoint (ends q) (ends t)) {z z' : s.turn.Ω}
    (hz : Sampling.record G.Z G.weight G.T q m.x = some z)
    (hz' : Sampling.record G.Z G.weight G.T t m.x = some z') :
    Disjoint ((turnCosts hs.ready hs.stamps).H z) ((turnCosts hs.ready hs.stamps).H z') :=
  G.eligible_disjoint hs.ready hs.stamps hs.products m.wiring m.first (m.sound j) hq ht hne hz hz'

end Staged


end Network
end Selection

end LinearCycles.Pieces
end
