module

public import LinearCycles.PackedCycle

/-! A failure of the uniform cycle conclusion would yield arbitrarily large instances of the actual weighted list problem without a disjoint choice. All constants precede the graph and the scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Sampling Guards

theorem packing_alternative :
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
                Selection.ReturnScale (1/10^100) (10^6) u D₂ s.size ∧
                ∃ p : G.PairedTour h hg ht' d J₀ c₀, 4 ≤ p.size ∧ p.FewReturns ∧
                  IsEmpty p.Packing := by
  obtain ⟨γ,hγ,ε,U,hU⟩ := return_alternative
  refine ⟨γ,hγ,ε,U,?_⟩
  intro u hu M ω hM hω hω'
  obtain ⟨t,ht',hp,h⟩ := hU u hu M ω hM hω hω'
  refine ⟨t,ht',hp,?_⟩
  intro J₀ d D₂ F₀ he c₀ hc₀
  obtain ⟨η,hη,hη',hr⟩ := h J₀ d D₂ F₀ he c₀ hc₀
  refine ⟨η,hη,hη',?_⟩
  intro γ₀ hg hle L
  obtain ⟨δ,hδ,hh⟩ := hr γ₀ hg hle (max (10000 * gapStart u) L)
  let δ' := γ₀ / (32 * ((gapStart u:ℝ) + 1))
  refine ⟨min δ δ',lt_min hδ (by unfold δ'; positivity),?_⟩
  intro V _ X e hn hc ht
  rcases hh V X e hn hc ht with ⟨c,hl⟩|⟨s,hs,he',G,h,hg',hm,h₁,p,h₄,hf,_⟩
  · exact Or.inl ⟨c,(mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hl⟩
  rcases isEmpty_or_nonempty p.Packing with hp|hp
  · exact Or.inr ⟨s,by omega,he',G,h,hg',hm,h₁,p,h₄,hf,hp⟩
  obtain ⟨w⟩ := hp
  obtain ⟨c,hl⟩ := w.cycle he h₄ h₁.large (by omega) hf
  exact Or.inl ⟨c,(mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans hl⟩

end LinearCycles.Pieces
end
