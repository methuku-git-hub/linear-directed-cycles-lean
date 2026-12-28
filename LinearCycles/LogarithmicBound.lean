module

public import LinearCycles.DiffuseAlternative

/-! A consequence for all graph orders. This bound retains a logarithmic loss from using only one vertex per turn in the bounded-length tour. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Kernel Real
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {e : V} {u r : ℕ}

open Pieces

theorem logarithmic_bound :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (V : Type) [Fintype V] (X : Digraph V),
      2 ≤ Nat.card V → Connected X → VertexTransitive X →
        ∃ C : Cycle X, κ * Nat.card V / (log (Nat.card V))^22 ≤ C.length := by
  obtain ⟨γ,c,hγ,hc,ha⟩ := diffuse_alternative
  let ξ : ℝ := 1/10^64
  obtain ⟨u,hu⟩ := ha ξ (by unfold ξ; positivity) le_rfl
  obtain ⟨M,hM⟩ := walk_scale_cycle hγ
  obtain ⟨δ,hδ,hd⟩ := hu u le_rfl M
  have hl : 0 < log 2 := log_pos (by norm_num)
  let κ := min (δ*(log 2)^22) (c^22/200)
  refine ⟨κ,lt_min (by positivity) (by positivity),?_⟩
  intro V _ X hn hX ht
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega : 0 < Fintype.card V)
  have hn' : (2:ℝ) ≤ Nat.card V := by exact_mod_cast hn
  have hv := log_le_log (by norm_num : (0:ℝ) < 2) hn'
  have hp := hl.trans_le hv
  rcases hd V X e hn hX ht with ⟨C,hC⟩|⟨R,K,hR,_,hr,_,_,_,hK⟩
  · refine ⟨C,le_trans ?_ hC⟩
    rw [div_le_iff₀ (by positivity),mul_right_comm δ]
    exact mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hv _) hδ.le))
      (by positivity)
  obtain ⟨C,hC⟩ := hM R hR.le V X e K ξ (by unfold ξ; positivity) le_rfl hX ht hK
  have hr' : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  refine ⟨C,le_trans ?_ hC⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hu' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 22)
    (Nat.cast_nonneg (α := ℝ) (Nat.card V))
  refine le_trans ?_ hu'
  calc
    _ ≤ c^22/200 * Nat.card V * (200*(R:ℝ)^22) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (by positivity)
    _ = _ := by ring

end LinearCycles
end
