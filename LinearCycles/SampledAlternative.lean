module

public import LinearCycles.DrawSetup
public import LinearCycles.RecordedAlternative

/-! Either the linear conclusion holds or there is a large selected scale with actual arc and seed outcomes meeting all initial degree and deletion tests. No local or moment hypothesis on the input graph is added. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Sampling

theorem sampled_alternative :
    ∃ γ : ℝ, 0 < γ ∧ ∃ ε : ℝ, ∃ U : ℕ, ∀ u ≥ U,
      ∀ (D₂ F₀ : ℕ), 2 ≤ D₂ → ∀ γ₀ : ℝ, 0 < γ₀ → γ₀ ≤ 1 → ∀ M : ℕ,
      ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
        2 ≤ Nat.card V → Connected X → ∀ ht : VertexTransitive X,
        (∃ c : Cycle X, δ * (Nat.card V:ℝ) ≤ c.length) ∨
          ∃ s : Selection ht e (1/10^100) ε (10^6) (10^8) u, M < s.size ∧
            (∀ a v, s.kernel a v ≤ exp (-(linearRate (1/10^100) (10^6) * s.size))) ∧
            ∃ (G : s.Network γ γ₀ (1/10^40) (1/10^170)) (h : s.Setup γ γ₀ D₂ F₀),
              ∃ x R₀, G.prepared h x R₀ := by
  obtain ⟨γ,hγ,ε,U,hU⟩ := recorded_alternative
  refine ⟨γ,hγ,ε,U,?_⟩
  intro u hu D₂ F₀ hd γ₀ hp hg M
  obtain ⟨N,hN⟩ := Selection.setup_large (ε := ε) (B := 10^8)
    (by norm_num : (0:ℝ) < 1/10^100) hγ γ₀ u (10^6) F₀ hd
  obtain ⟨δ,hδ,hg'⟩ := hU u hu γ₀ hp (max N M)
  refine ⟨δ,hδ,?_⟩
  intro V _ X e hn hc ht
  rcases hg' V X e hn hc ht with h|⟨s,hs,hh,⟨G⟩⟩
  · exact Or.inl h
  have ha := hN V X e ht s (by omega)
  exact Or.inr ⟨s,by omega,hh,G,ha,G.choose_prepared ha hc hg le_rfl (by norm_num)⟩

end LinearCycles.Pieces
end
