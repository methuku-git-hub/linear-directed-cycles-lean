module

public import LinearCycles.TourCost
public import LinearCycles.PairedAlternative

/-! Choose the auxiliary tour with the strong-pair bound, the post-deletion bounds, and a first-moment estimate for an arbitrary adjacent-record cost. The tour may depend on that cost. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Sampling Guards

theorem weighted_alternative :
    ∃ γ : ℝ, 0 < γ ∧ ∃ ε : ℝ, ∃ U : ℕ, ∀ u ≥ U, ∀ M ω : ℝ, 0 ≤ M → 0 < ω → ω ≤ 1 →
      ∃ t : ℝ, ∃ ht' : MomentRate (1/10^100) M ω u (10^6) t, 0 < Selection.momentSlope ω t ∧
      ∀ (J₀ d D₂ F₀ : ℕ), Exponents J₀ d D₂ F₀ → ∀ c₀ : ℝ, 0 < c₀ →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ γ₀ : ℝ, 0 < γ₀ → γ₀ ≤ η → ∀ L : ℕ,
      ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
        2 ≤ Nat.card V → Connected X → ∀ ht : VertexTransitive X,
        (∃ c : Cycle X, δ * (Nat.card V:ℝ) ≤ c.length) ∨
          ∃ s : Selection ht e (1/10^100) ε (10^6) (10^8) u, L < s.size ∧
            (∀ a v, s.kernel a v ≤ exp (-(linearRate (1/10^100) (10^6) * s.size))) ∧
            ∃ (G : s.Network γ γ₀ (1/10^40) (1/10^170)) (h : s.Setup γ γ₀ D₂ F₀) (hg : γ₀ ≤ 1),
              Selection.Network.TourMargins s.size ∧
                ∀ F : s.turn.Ω → s.turn.Ω → ℝ, (∀ y z, 0 ≤ F y z) →
                ∃ p : G.PairedTour h hg ht' d J₀ c₀, 4 ≤ p.size ∧
                  p.nextCost F ≤ 8192*arcRate γ₀ s.size*(s.size:ℝ)^200 *
                    Selection.Network.comparisonCost (s := s) F := by
  obtain ⟨γ,hγ,ε,U,hU⟩ := reservation_alternative
  refine ⟨γ,hγ,ε,U,?_⟩
  intro u hu M ω hM hω hω'
  obtain ⟨t,ht',hp,h⟩ := hU u hu M ω hM hω hω'
  refine ⟨t,ht',hp,?_⟩
  intro J₀ d D₂ F₀ he c₀ hc₀
  obtain ⟨η,hη,hη',hr⟩ := Selection.Network.density_choice
    (by norm_num : (0:ℝ) < 1/10^100) hc₀ u (10^6)
  refine ⟨η,hη,hη',?_⟩
  intro γ₀ hg hle L
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((Selection.Network.offer_setup D₂).and Selection.Network.tour_margins)
  obtain ⟨δ,hδ,hh⟩ := h J₀ d D₂ F₀ he γ₀ hg (hle.trans hη') (max N L)
  refine ⟨δ,hδ,?_⟩
  intro V _ X e hn hc ht
  rcases hh V X e hn hc ht with h|⟨s,hs,he',G,h,_⟩
  · exact Or.inl h
  obtain ⟨h₁,hm⟩ := hN s.size (by omega)
  have hg' := hle.trans hη'
  refine Or.inr ⟨s,by omega,he',G,h,hg',hm,fun F hF =>
    G.weighted_tour h hg' ht' he hc le_rfl (by norm_num) h₁ hc₀ ?_ F hF⟩
  refine (mul_le_mul_of_nonneg_left hle ?_).trans hr
  unfold Selection.Network.densityCost
  have := spreadConstant_pos u (u^60) (C := 10^6) (by norm_num : (0:ℝ) < 1/10^100)
  positivity

end LinearCycles.Pieces
end
