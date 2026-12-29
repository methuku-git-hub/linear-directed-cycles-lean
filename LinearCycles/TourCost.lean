module

public import LinearCycles.TourTriple

/-! The same choice of both reservation experiments and of the tour also controls any prescribed nonnegative cost on two consecutive records. The estimate uses the original concatenated walk measure. -/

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

def comparisonCost (F : s.turn.Ω → s.turn.Ω → ℝ) :=
  (s.turn.paths.join s.turn.paths).bill (observe F)

include he in
theorem weighted_tour (hc : Connected X) (htau : τ ≤ 1/10^40) (hξ : 3*ξ ≤ τ^4)
    (h₁ : OfferSetup s.size D₂) {c₀ : ℝ} (hc₀ : 0 < c₀) (hd : densityCost u C α * γ₀ ≤ c₀)
    (F : s.turn.Ω → s.turn.Ω → ℝ) (hF : ∀ y z, 0 ≤ F y z) :
    ∃ p : G.PairedTour hs hg ht' d J₀ c₀, 4 ≤ p.size ∧
      p.nextCost F ≤ 8192*arcRate γ₀ s.size*(s.size:ℝ)^200 * comparisonCost (s := s) F := by
  obtain ⟨m,hm⟩ := G.both_draws_extra hs hg ht' he hc htau hξ h₁
    (join_selection s.turn.paths G.frame G.exclude F hF G.rates)
  obtain ⟨j,hj⟩ := m.pair_choice he hc₀ hd
  obtain ⟨f,hf⟩ := m.data.tour j
  let p : G.PairedTour hs hg ht' d J₀ c₀ := ⟨m,j,hj,f,fun i => (hf i).1,fun i => (hf i).2⟩
  have h₄ := p.four hc hξ
  refine ⟨p,h₄,((p.next_total F hF h₄).trans hm).trans_eq ?_⟩
  rw [show (s.size:ℝ)^200 = (degreeScale s.size)^2 from
    (pow_mul (s.size:ℝ) 100 2),← G.scales.degree]
  unfold comparisonCost
  ring



end Network
end Selection

end LinearCycles.Pieces
end
