module

public import LinearCycles.TrialScale

/-! Quantitative margins for the edge test and the two budgets in a round. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
namespace ChargeScale
variable {N : ℕ} {p : ℝ} (h : ChargeScale N)
include h

theorem four : 4 ≤ (N:ℝ) := by exact_mod_cast h.large

theorem pos : 0 < (N:ℝ) := lt_of_lt_of_le (by norm_num) h.four

theorem cut : 0 < heavyCut N := by
  have := h.pos
  unfold heavyCut
  positivity

theorem cards :
    (N:ℝ)^2 + (N:ℝ)^2 * pinCap N / heavyCut N ≤ 2*(N:ℝ)^22 := by
  have hh : (1:ℝ) ≤ N := by linarith only [h.four]
  have hl : (N:ℝ)^2 ≤ (N:ℝ)^22 := pow_le_pow_right₀ hh (by norm_num)
  rw [heavyCut,one_div,div_inv_eq_mul]
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.cap
    (sq_nonneg (N:ℝ))) (by positivity : 0 ≤ (N:ℝ)^20)
  linarith only [hu,hl]

theorem mu_lower (hp : 0 < p) : p ≤ p * (N:ℝ)^21 / 4 := by
  have hh : (1:ℝ) ≤ N := by linarith only [h.four]
  have hn : (4:ℝ) ≤ (N:ℝ)^21 :=
    h.four.trans (le_self_pow₀ hh (by norm_num))
  linarith only [mul_le_mul_of_nonneg_left hn hp.le]

theorem rough (hp : 0 < p) :
    (2*p*pinCap N+p)*endCount N ≤ 3*p*endCount N := by
  exact mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left h.cap hp.le]) (by unfold endCount; positivity)

theorem mu_upper (hp : 0 < p) :
    (2*p*pinCap N+p)*endCount N / heavyCut N ≤ p * (N:ℝ)^21 / 4 := by
  refine (div_le_div_of_nonneg_right (h.rough hp) h.cut.le).trans ?_
  rw [heavyCut,one_div,div_inv_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h.load (by positivity : 0 ≤ p*(N:ℝ)^20)]

theorem light_mean (hp : 0 < p) (hu : p ≤ heavyCut N) :
    (2*p*pinCap N+p)*endCount N ≤ allowance N / 2 / 2 := by
  refine (h.rough hp).trans ?_
  have hn : 0 ≤ endCount N := by unfold endCount; positivity
  linarith only [mul_le_mul_of_nonneg_right hu hn,h.mean]

theorem fine_margin (hp : 0 < p) (hu : p ≤ heavyCut N) :
    exponent N ≤ p * fineRate N / (24*((N:ℝ)^2*p^4)) := by
  have := h.pos
  rw [le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 3)
    (by unfold exponent; positivity : 0 ≤ exponent N * (24*(N:ℝ)^2))
  have hk : exponent N * (24*((N:ℝ)^2*p^3)) ≤ fineRate N := by
    linarith only [hh,h.fineTail]
  linarith only [mul_le_mul_of_nonneg_left hk hp.le]

end ChargeScale
end Lists

end LinearCycles.ListChoice
end
