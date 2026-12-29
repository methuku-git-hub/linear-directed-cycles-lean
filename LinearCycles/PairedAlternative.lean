module

public import LinearCycles.ReservationAlternative
public import LinearCycles.PairedTour

/-! The strong-pair coefficient may be prescribed after choosing the exponents. Every sufficiently small positive arc density then works, and the scale threshold may depend on that density. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Sampling Guards

theorem paired_alternative :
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
              Nonempty (G.PairedTour h hg ht' d J₀ c₀) := by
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
  have h₁ := hle.trans hη'
  obtain ⟨δ,hδ,hh⟩ := h J₀ d D₂ F₀ he γ₀ hg h₁ L
  refine ⟨δ,hδ,?_⟩
  intro V _ X e hn hc ht
  rcases hh V X e hn hc ht with h|⟨s,hs,he',G,h,⟨m⟩⟩
  · exact Or.inl h
  refine Or.inr ⟨s,hs,he',G,h,h₁,G.make_tour h h₁ ht' he hc₀ ?_ m⟩
  refine (mul_le_mul_of_nonneg_left hle ?_).trans hr
  unfold Selection.Network.densityCost
  have := spreadConstant_pos u (u^60) (C := 10^6) (by norm_num : (0:ℝ) < 1/10^100)
  positivity

end LinearCycles.Pieces
end
