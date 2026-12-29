module

public import LinearCycles.DrawPairs
public import LinearCycles.DrawMoments
public import LinearCycles.SampledAlternative

/-! A general alternative with both simultaneous reservations and the original network conclusions. The positive moment rate is fixed before the arc density. Arbitrarily large lower thresholds on the selected scale remain available. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Sampling Guards

theorem reservation_alternative :
    ∃ γ : ℝ, 0 < γ ∧ ∃ ε : ℝ, ∃ U : ℕ, ∀ u ≥ U, ∀ M ω : ℝ, 0 ≤ M → 0 < ω → ω ≤ 1 →
      ∃ t : ℝ, ∃ ht' : MomentRate (1/10^100) M ω u (10^6) t, 0 < Selection.momentSlope ω t ∧
      ∀ (J₀ d D₂ F₀ : ℕ), Exponents J₀ d D₂ F₀ →
      ∀ γ₀ : ℝ, 0 < γ₀ → ∀ hg : γ₀ ≤ 1, ∀ L : ℕ,
      ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
        2 ≤ Nat.card V → Connected X → ∀ ht : VertexTransitive X,
        (∃ c : Cycle X, δ * (Nat.card V:ℝ) ≤ c.length) ∨
          ∃ s : Selection ht e (1/10^100) ε (10^6) (10^8) u, L < s.size ∧
            (∀ a v, s.kernel a v ≤ exp (-(linearRate (1/10^100) (10^6) * s.size))) ∧
            ∃ (G : s.Network γ γ₀ (1/10^40) (1/10^170)) (h : s.Setup γ γ₀ D₂ F₀),
              Nonempty (G.CheckedDraws h hg ht' d J₀) := by
  obtain ⟨γ,hγ,ε,U,hU⟩ := sampled_alternative
  refine ⟨γ,hγ,ε,U,?_⟩
  intro u hu M ω hM hω hω'
  obtain ⟨t,ht'⟩ := moment_rate (by norm_num : (0:ℝ) < 1/10^100) hM hω hω' u (10^6)
  refine ⟨t,ht',Selection.slope_pos hω ht'.pos,?_⟩
  intro J₀ d D₂ F₀ he γ₀ hp hg L
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Selection.Network.offer_setup D₂)
  have hd := Selection.exponents_large he
  obtain ⟨δ,hδ,hh⟩ := hU u hu D₂ F₀ (by omega) γ₀ hp hg (max N L)
  refine ⟨δ,hδ,?_⟩
  intro V _ X e hn hc ht
  rcases hh V X e hn hc ht with h|⟨s,hs,he',G,h,_⟩
  · exact Or.inl h
  exact Or.inr ⟨s,by omega,he',G,h,G.both_draws h hg ht' he hc le_rfl (by norm_num)
    (hN s.size (by omega))⟩

end LinearCycles.Pieces
end
