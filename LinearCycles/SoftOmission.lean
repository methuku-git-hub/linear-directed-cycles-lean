module

public import LinearCycles.SoftAverage

/-! A comparison site at metric distance at least N has rapidly decreasing weight. Even with N² positions on each list the total loss is bounded by a constant depending only on the metric scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Encounters
variable {W : Kernel V} {I I' : Type} {U : Finset I} {z : I → V} {M ω t : ℝ}
  {N : ℕ} {Y : Finset V} {v : V}
variable {a b : V}

omit [Fintype V] in
theorem far_affinity (hω : 0 < ω) (hn : 1 ≤ (N:ℝ))
    (hf : best W a b < exp (-(N:ℝ))) :
    affinity W ω a b ≤ softCost ω / (N:ℝ)^4 := by
  have hp : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  unfold affinity
  split
  next h =>
    have hl : (N:ℝ) ≤ -log (best W a b) := by linarith only [(log_lt_iff_lt_exp h).mpr hf]
    have hh := mul_le_mul_of_nonneg_left hl hω.le
    refine (psi_inverse ((mul_pos hω hp).le.trans hh)).trans ?_
    have h₁ := pow_le_pow_left₀ (mul_pos hω hp).le
      (hh.trans (le_add_of_nonneg_left zero_le_one)) 6
    rw [mul_pow] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by decide : 4 ≤ 6))
      (pow_nonneg hω.le 6)
    convert div_le_div_of_nonneg_left (exp_pos 9).le
      (by positivity : 0 < ω^6*(N:ℝ)^4) (h₂.trans h₁) using 1
    unfold softCost
    ring
  exact div_nonneg (softCost_pos hω).le (by positivity)

omit [Fintype V] in
theorem omitted_sum (hω : 0 < ω) (hn : 1 ≤ (N:ℝ)) (hu : U.card ≤ N^2)
    {S : Finset I'} (hs : S.card ≤ N^2) {y : I' → V}
    (hf : ∀ i ∈ U, ∀ j ∈ S, best W (z i) (y j) < exp (-(N:ℝ))) :
    overlapSum W ω U z S y ≤ softCost ω := by
  have hp : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  have h₁ : (S.card:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast hs
  have h₂ : (U.card:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast hu
  have he := softCost_pos hω
  unfold overlapSum softHits
  refine le_trans (sum_le_sum fun j hj => sum_le_sum fun i hi =>
    far_affinity hω hn (hf i hi j hj)) ?_
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (by positivity : 0 ≤ softCost ω / (N:ℝ)^4)).trans_eq (by field_simp)

end LinearCycles.Pieces
end
