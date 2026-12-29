module

public import LinearCycles.EligibleSite

/-! The actual Bernoulli offer law and the ledger have a single feasible allocation controlling both types of constraints. -/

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

include G in
theorem odds :
    (arcRate γ₀ s.size * massScale γ₀ s.size / offerSize s.size)⁻¹ * degreeScale s.size =
      offerSize s.size := by
  rw [G.scales.degree,inv_div,div_mul_cancel₀ _ G.degree_pos.ne']

include G in
theorem odds_value :
    (arcRate γ₀ s.size * massScale γ₀ s.size / offerSize s.size)⁻¹ =
      offerSize s.size / degreeScale s.size := by rw [G.scales.degree,inv_div]

variable {l : ℕ} (b₀ : OrderScale s.size D₂ l)

abbrev rulesOnOffers :=
  (G.ledger a h w hs h₀).enforced G.offer_ratio b₀

theorem offer_incidence (i : ↥(G.board (turnCosts a h) x w)) :
    (G.rulesOnOffers a h hs w h₀ b₀).expected (G.offerLaw _) i ≤
      (offerSize s.size / degreeScale s.size)/10^6 := by
  rw [← G.odds_value]
  exact (G.ledger a h w hs h₀).enforced_expected G.offer_ratio b₀ G.odds i

theorem remove_offers (y : ↥(G.board (turnCosts a h) x w) → Bool)
    (hy : (Law.independent (G.offerLaw _)).mass y ≠ 0) :
    let D := G.rulesOnOffers a h hs w h₀ b₀
    ∃ z, Feasible D.uses (fun i => D.fee i y) z ∧ ∀ S ⊆ D.survivors z,
      (∀ i ∈ S, y i = true) → (G.ledger a h w hs h₀).Sound S :=
  (G.ledger a h w hs h₀).remove G.offer_ratio b₀ hy

end Network
end Selection

end LinearCycles.Pieces
end
