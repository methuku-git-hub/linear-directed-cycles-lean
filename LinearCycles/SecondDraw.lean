module

public import LinearCycles.OfferVicinity

/-! Choose the actual offer sample with the complete list, allocation, matching and wiring guarantees, allowing additional local reservation events. -/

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
  (a₁ : WitnessScale s.size (l+2))
  (hc : Connected X) (hξ : 3*ξ ≤ τ^4)
  (hl : ListHeight γ γ₀ s.size n)
  (F : Law.Family V (fun _ : ↥(G.board (turnCosts a h) x w) => Bool))
  (hF : F.Bounds (G.offerLaw _) X (2*s.size^4) (Cascade.station finish)
    (6*height s.size) ((s.size:ℝ)^20))

include hc hξ hl a₀ a₁ hF in
theorem draw_matched :
    let M := G.board (turnCosts a h) x w
    let D := G.rulesOnOffers a h hs w h₀ b₀
    ∃ y, (Law.independent (G.offerLaw ↥M)).mass y ≠ 0 ∧ F.pass y ∧
      ∀ f, Feasible D.uses (fun i => D.fee i y) f →
        Nonempty (Matched R₀ w (Cascade.offers M y \ Cascade.blocked D f)
          (arcRate γ₀ s.size) (offerSize s.size)) := by
  let L := G.ledger a h w hs h₀
  exact matched_draw (G.sampled _ h₀) (G.weighted hc hξ hl) G.frame.small
    (zero_lt_one.trans_le G.scales.center) G.scales.positive (G.cover hξ hl)
    G.volume_estimate G.scales.degree a₁ h₀.checked G.offer_ratio F ht
    (G.offer_board (turnCosts a h) w a₀ h₀)
    (G.rulesOnOffers a h hs w h₀ b₀) (G.range_rules a h hs w h₀ b₀)
    (L.enforced_read b₀ G.offer_ratio) (L.enforced_rank b₀ G.offer_ratio)
    (L.enforced_expected G.offer_ratio b₀ G.odds) G.odds hF w h₀.robust


end Network
end Selection

end LinearCycles.Pieces
end
