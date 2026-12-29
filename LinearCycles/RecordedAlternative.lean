module

public import LinearCycles.NetworkAlternative

/-! The quantitative alternative at fixed absolute constants. The final density multiplier is arbitrary and can be chosen after the fixed ball scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Sampling

theorem recorded_alternative :
    ∃ γ : ℝ, 0 < γ ∧ ∃ ε : ℝ, ∃ U : ℕ, ∀ u ≥ U, ∀ γ₀ : ℝ, 0 < γ₀ → ∀ M : ℕ,
      ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V),
        2 ≤ Nat.card V → Connected X → ∀ ht : VertexTransitive X,
        (∃ c : Cycle X, δ * (Nat.card V:ℝ) ≤ c.length) ∨
          ∃ s : Selection ht e (1/10^100) ε (10^6) (10^8) u, M < s.size ∧
            (∀ a v, s.kernel a v ≤ exp (-(linearRate (1/10^100) (10^6) * s.size))) ∧
            Nonempty (s.Network γ γ₀ (1/10^40) (1/10^170)) := by
  have hC : 3 ≤ (10:ℕ)^6 := by norm_num
  have hB : 401*10000 ≤ (10:ℕ)^8 := by norm_num
  have hb : 20 ≤ (10:ℕ)^30 := by norm_num
  have he : 21*localDegree (10^6) (10^8) ≤ 10^30 := by norm_num [localDegree]
  exact ⟨_,walkExponent_pos (10^6) (by norm_num : 0 < (10:ℕ)^30)
    (by norm_num : 0 < (10:ℕ)^8),network_alternative hC hB hb he
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end LinearCycles.Pieces
end
