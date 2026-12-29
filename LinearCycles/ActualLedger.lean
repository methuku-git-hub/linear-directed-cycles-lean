module

public import LinearCycles.TariffBounds
public import LinearCycles.OfferConflict

/-! The supported first draw supplies the bounds on both kinds of load for the actual cells of the second sample. -/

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
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1) (hr : ReserveScale s.size)
  (c : s.Costs)
open Allocation
variable {n : ℕ} {x : Draw X s.turn.Ω} {A : Finset (Arc V)}
variable (hs : ProductScale s.size D₂ n)
variable (ha : ArcBudget s.size) (htau : τ ≤ 1/10^40)
variable {R₀ : Bool → Finset (Arc V)} (w : ExitWiring R₀)
  (a₀ : PartnerScale s.size) (hd : G.FirstDraw c D₂ n x R₀)
variable {q t : Turn V} {k : Turn V ⊕ V}
variable (h₀ : G.FirstDraw (turnCosts a h) D₂ n x R₀)

def ledger (hs : ProductScale s.size D₂ n)
    (h₀ : G.FirstDraw (turnCosts a h) D₂ n x R₀) :
    Ledger ↥(G.board (turnCosts a h) x w) (Turn V) V s.size D₂ where
  pool := G.pool (turnCosts a h) x (unionArcs R₀)
  allow := bundles w _
  value := G.tariff (turnCosts a h) x (unionArcs R₀)
  allowed _ _ hq := (G.in_pool _).mpr (G.board_fit (turnCosts a h) w h₀ hq)
  size := bundle_size w
  count q := by
    rw [filter_congr_decidable]
    exact bundle_count w _ q
  nn := G.tariff_nn _
  upper := G.tariff_le _
  lower := G.tariff_floor a h
  column := G.tariff_column a h hs h₀
  total _ hq := G.tariff_total _ hq
  pair _ hq := G.tariff_pair _ hq
  symm _ hq _ ht := G.tariff_symm _ hq ht
  same _ _ hq _ ht := G.tariff_shared _ (bundle_shared w hq ht)

theorem board_records {i : ↥(G.board (turnCosts a h) x w)}
    (hq : q ∈ (G.ledger a h w hs h₀).allow i) :
    ∃ z, G.savedTurns x (unionArcs R₀) q = some z ∧
      ∀ v, G.payment (turnCosts a h) x q v = (turnCosts a h).F z v := by
  have ht := G.board_fit (turnCosts a h) w h₀ hq
  cases he : Sampling.record G.Z G.weight G.T q x with
  | none => exact (ht.2.1 he).elim
  | some z =>
    refine ⟨z,by rw [savedTurns,ite_eq_left ht.1,he],fun v => ?_⟩
    rw [payment,Sampling.load,he]
    rfl

end Network
end Selection

end LinearCycles.Pieces
end
