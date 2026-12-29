module

public import LinearCycles.SampledAlternative
public import LinearCycles.StageOffers

/-! Either there is already a linear cycle or an arbitrarily large selected scale supports both samples and the disjoint perfect matchings. The remaining task is to fill the interiors in the original graph. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Sampling

theorem staged_alternative :
    ∃ γ : ℝ, 0 < γ ∧ ∃ ε : ℝ, ∃ U : ℕ, ∀ u ≥ U,
      ∀ (D₂ F₀ : ℕ), 2 ≤ D₂ → ∀ γ₀ : ℝ, 0 < γ₀ → γ₀ ≤ 1 → ∀ M : ℕ,
      ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
        2 ≤ Nat.card V → Connected X → ∀ ht : VertexTransitive X,
        (∃ c : Cycle X, δ * (Nat.card V:ℝ) ≤ c.length) ∨
          ∃ s : Selection ht e (1/10^100) ε (10^6) (10^8) u, M < s.size ∧
            (∀ a v, s.kernel a v ≤ exp (-(linearRate (1/10^100) (10^6) * s.size))) ∧
            ∃ (G : s.Network γ γ₀ (1/10^40) (1/10^170)) (h : s.Setup γ γ₀ D₂ F₀),
              Nonempty (G.Staged h) := by
  obtain ⟨γ,hγ,ε,U,hU⟩ := sampled_alternative
  refine ⟨γ,hγ,ε,U,?_⟩
  intro u hu D₂ F₀ hd γ₀ hp hg M
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Selection.Network.offer_setup D₂)
  obtain ⟨δ,hδ,hh⟩ := hU u hu D₂ F₀ hd γ₀ hp hg (max N M)
  refine ⟨δ,hδ,?_⟩
  intro V _ X e hn hc ht
  rcases hh V X e hn hc ht with h|⟨s,hs,he,G,h,x,R₀,h₀⟩
  · exact Or.inl h
  exact Or.inr ⟨s,by omega,he,G,h,G.stage_from h hc (by norm_num) (hN s.size (by omega)) h₀⟩

end LinearCycles.Pieces
end
