module

public import LinearCycles.TariffLocation
public import LinearCycles.RuleDistances
public import LinearCycles.DrawToMatching

/-! The actual offer constraints have the required range, and the cells left after excluding bad partners satisfy the offer board hypotheses. -/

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
  {S : Finset ↥(G.board (turnCosts a h) x w)}
  (hu : (G.ledger a h w hs h₀).Sound S)
variable {l : ℕ} (b₀ : OrderScale s.size D₂ l)

theorem ledger_located :
    (G.ledger a h w hs h₀).Located X (s.size^4) (Cascade.station finish) anchor := by
  have he (i : ↥(G.board (turnCosts a h) x w)) (q)
      (hq : q ∈ (G.ledger a h w hs h₀).allow i) :
      q.1.2 = Cascade.station finish i :=
    congrArg Prod.snd (bundle_ends w hq).2
  refine ⟨he,?_⟩
  intro i q hq k hk
  rw [← he i q hq]
  exact G.tariff_near a h h₀.support hk

theorem range_rules :
    Cascade.RangeBound X (s.size^4) finish (G.rulesOnOffers a h hs w h₀ b₀) := by
  intro t i hi j hj
  exact (G.ledger_located a h hs w h₀).span b₀ G.offer_ratio t hi hj

include a₀ hd in
theorem offer_board : Cascade.Board start finish must (G.board c x w) (degreeScale s.size) := by
  refine sampled_board (G.sampled c hd) G.scales.degree G.normalized ?_ (G.board_loss c w a₀ hd)
  intro q hq
  simp only [board,Wiring.allowedCells,mem_sdiff] at hq
  exact hq.1


end Network
end Selection

end LinearCycles.Pieces
end
