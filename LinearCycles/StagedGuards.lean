module

public import LinearCycles.StagedBounds
public import LinearCycles.OfferLocale

/-! Both reservation experiments on the selected network, with the second disclosure order on the actual surviving board. The order exists because the tour uses at least one offered cell. -/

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
variable {G hs} (m : G.Staged hs)
variable (hg : γ₀ ≤ 1)

abbrev initialGuard (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀) (hg : γ₀ ≤ 1) :=
  G.firstGuard hg hs.reserve (turnCosts hs.ready hs.stamps)

abbrev frozen := G.savedTurns m.x (unionArcs m.colors)
abbrev nextGuard (hg : γ₀ ≤ 1) :=
  G.secondGuard hs.reserve (turnCosts hs.ready hs.stamps) m.frozen m.book.allow
    m.book.size (bundle_count m.wiring m.table) ((initialGuard G hs hg).allSites m.x)
    (G.retained_residual hs.ready hs.stamps hg hs.reserve hs.products m.first Subset.rfl)

abbrev stations (v : V) :=
  region (ι := ↥m.table) X (2*s.size^4) (Cascade.station finish) {v}

theorem table_nonempty : Nonempty ↥m.table := by
  have hn : 2 ≤ Fintype.card ↥m.kept := by exact_mod_cast m.order.trans m.size.1
  obtain ⟨e,he⟩ := m.tour (fun _ => ⟨0,m.scales.many.1⟩)
  have hh := (he ⟨0,by omega⟩).2
  simp only [eligible,Ledger.eligible,mem_biUnion] at hh
  obtain ⟨i,_,_⟩ := hh
  exact ⟨i⟩

theorem station_ok (i : ↥m.table) (q : Turn V) (hq : q ∈ m.book.allow i) :
    q.1.2 = Cascade.station finish i :=
  congrArg Prod.snd (bundle_ends m.wiring hq).2

theorem later_window (v : V) : (m.nextGuard hg).withinSites (m.stations v) (s.nearSites v) :=
  G.offer_window m.frozen m.book.allow _ m.book.size (bundle_count m.wiring m.table) m.station_ok m.first.support
    (G.saved _ _) hs.ready hs.stamps hs.reserve _ v

theorem later_event (v : V) (d : ℕ) :
    G.localized v d (G.byOffer m.frozen m.book.allow v d) Prod.snd (m.stations v) :=
  G.offered_local m.frozen m.book.allow _ m.station_ok m.first.support (G.saved _ _) v d

theorem next_order {J₀ : ℕ} (he : Exponents J₀ d D₂ F₀) :
    ∃ J : ℕ → ↥m.table, Stage (m.nextGuard hg) s.p J (Fintype.card ↥m.table) F₀ D₂ := by
  let : Nonempty ↥m.table := m.table_nonempty
  exact (m.nextGuard hg).stage hs.ready.last.toWindowScale le_rfl he.limits.2.2.1

end Staged


end Network
end Selection

end LinearCycles.Pieces
end
