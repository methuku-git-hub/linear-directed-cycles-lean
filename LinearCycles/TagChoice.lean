module

public import LinearCycles.WalkBudget

/-! Choose the lower tag threshold before the ball scale. The choice is
uniform in the upper truncation and the power of the tag law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real
variable {α ε : ℝ} {H m b C u L : ℕ}

def levels (H L : ℕ) := ((range (L+1)).image fun i => 2^i).filter (fun i => H < i)

theorem level_iff {i : ℕ} : i ∈ levels H L ↔ H < i ∧ ∃ j ≤ L, 2^j = i := by
  simp [levels,and_comm]

theorem sparse_levels (H L : ℕ) : Lacunary (levels H L) := by
  apply powers_two
  intro i hi
  obtain ⟨j,_,rfl⟩ := (level_iff.mp hi).2
  exact ⟨j,rfl⟩

structure Start (α ε : ℝ) (H : ℕ) : Prop where
  pos : 1 ≤ H
  mean : 400 ≤ α*(H:ℝ)^9
  cost : 124416 * (1/(H:ℝ)) ≤ ε/12

theorem start_exists (ha : 0 < α) (he : 0 < ε) : ∃ H, Start α ε H := by
  obtain ⟨H,hh⟩ := exists_nat_gt (max 1 (max (400/α) (1492992/ε)))
  obtain ⟨hp,hs⟩ := max_lt_iff.mp hh
  obtain ⟨hc,hf⟩ := max_lt_iff.mp hs
  have hg : 0 < (H:ℝ) := by linarith
  refine ⟨H,by exact_mod_cast hp.le,?_,?_⟩
  · have hu := le_self_pow₀ hp.le (by decide : (9:ℕ) ≠ 0)
    exact le_trans (by linarith [(div_lt_iff₀ ha).mp hc] : 400 ≤ α*H)
      (mul_le_mul_of_nonneg_left hu ha.le)
  rw [← mul_div_assoc,div_le_iff₀ hg]
  linarith [(div_lt_iff₀ he).mp hf]

theorem Start.law (h : Start α ε H) (hb : 20 ≤ b) (L : ℕ) :
    markMass (levels H L) b ≤ 1 :=
  mark_mass (by omega) (sparse_levels H L) (fun _ hi => lt_of_le_of_lt h.pos (level_iff.mp hi).1)

def score (α : ℝ) (i : ℕ) := α*i + (i:ℝ)^((9:ℝ)/10)

theorem score_bounds (ha : α ≤ 1) (i : ℕ) : α*i ≤ score α i ∧ score α i ≤ 2*i := by
  unfold score
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  by_cases hi : i = 0
  · simp [hi,Real.zero_rpow (by norm_num : (9:ℝ)/10 ≠ 0)]
  have hp : (1:ℝ) ≤ i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hi)
  have hu := Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (9:ℝ)/10 ≤ 1)
  rw [Real.rpow_one] at hu
  linarith [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ (i:ℝ))]

end LinearCycles.Pieces
end
