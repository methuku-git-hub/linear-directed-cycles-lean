module

public import LinearCycles.Reduction
public import DirectedCycles.FiniteStructuralTheorems

/-! Fixed-scale implication for the underlying undirected ball. -/

public section
open DirectedCycles
namespace LinearCycles

theorem small_growth_nat : SmallGrowthBound := reduction finite_tripling_structure

/-- Appendix, in the form used in Section 10. The small constant is absolute.
The cycle fraction can depend on the chosen scale, but is uniform in X and n. -/
theorem small_growth :
    ∃ ε : ℝ, 0 < ε ∧ ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
      2 ≤ Nat.card V → Connected X → VertexTransitive X →
      (Nat.card (relationBall (undirected X) e s) : ℝ) ≤ ε * (s : ℝ)^3 →
      ∃ C : Cycle X, δ * (Nat.card V : ℝ) ≤ C.length := by
  obtain ⟨K, s₀, hK, h⟩ := small_growth_nat
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hKr, s₀, ?_⟩
  intro s hs
  obtain ⟨M, hM, hg⟩ := h s hs
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨(M : ℝ)⁻¹, inv_pos.mpr hMr, ?_⟩
  intro V _ X e hn hc ht hb
  rw [le_inv_mul_iff₀ hKr, mul_comm] at hb
  obtain ⟨C, hC⟩ := hg V X e hn hc ht (by exact_mod_cast hb)
  refine ⟨C, (inv_mul_le_iff₀ hMr).mpr ?_⟩
  exact_mod_cast hC

end LinearCycles
