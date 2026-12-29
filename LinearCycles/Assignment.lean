module

public import LinearCycles.SecondDraw

/-! All available offers were activated. Every subset satisfies the pair and order constraints, including every selection from the disjoint matchings. -/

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
    (6*height s.size) ((s.size:ℝ)^19))

structure Assigned (hs : ProductScale s.size D₂ n)
    (h₀ : G.FirstDraw (turnCosts a h) D₂ n x R₀)
    (y : ↥(G.board (turnCosts a h) x w) → Bool) where
  available : Finset (Cell (Active R₀))
  subset : available ⊆ G.board (turnCosts a h) x w
  offered : ∀ i : ↥(G.board (turnCosts a h) x w), i.val ∈ available → y i = true
  sound : ∀ U : Finset ↥(G.board (turnCosts a h) x w), (∀ i ∈ U, i.val ∈ available) → (G.ledger a h w hs h₀).Sound U
  matching : Matched R₀ w available (arcRate γ₀ s.size) (offerSize s.size)

include hc hξ hl a₀ a₁ b₀ hF in
theorem second_with :
    ∃ y, (Law.independent (G.offerLaw _)).mass y ≠ 0 ∧ F.pass y ∧
      Nonempty (G.Assigned a h w hs h₀ y) := by
  obtain ⟨y,hy,hp,hf⟩ := G.draw_matched a h hs w a₀ h₀ b₀ a₁ hc hξ hl F hF
  obtain ⟨z,hz,hu⟩ := G.remove_offers a h hs w h₀ b₀ y hy
  obtain ⟨f⟩ := hf z hz
  let D := G.rulesOnOffers a h hs w h₀ b₀
  let M := G.board (turnCosts a h) x w
  let P := Cascade.offers M y \ Cascade.blocked D z
  have he : ∀ i : ↥M, i.val ∈ P → y i = true ∧ i ∈ D.survivors z :=
    by
      intro i hi
      have ha := Cascade.allowed_iff (z := y) (s := z) D i
      simp only [P,mem_sdiff] at ha hi
      exact ha.mp hi
  refine ⟨y,hy,hp,⟨⟨P,sdiff_subset.trans Cascade.offers_sub,fun i hi => (he i hi).1,?_,f⟩⟩⟩
  intro U hU
  exact hu U (fun i hi => (he i (hU i hi)).2) (fun i hi => (he i (hU i hi)).1)


end Network
end Selection

end LinearCycles.Pieces
end
