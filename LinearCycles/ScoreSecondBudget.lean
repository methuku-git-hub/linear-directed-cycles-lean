module

public import LinearCycles.ComponentBounds

/-! Elementary bounds for rescaling a masked mass, adding the rejection allowance and combining the four errors in the second moment. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
open Lists
variable {N : ℕ} {p u y : ℝ}

theorem rejection_upper (hc : Clock N p) (hn : 4 ≤ (N:ℝ)) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ rejectionBudget N p u ∧ rejectionBudget N p u ≤ p := by
  have hp := hc.positive
  have hh := rate_anti (N := N) (by linarith only [hn]) (by norm_num : 1 ≤ 300)
  have hx : trialRate N 1 ≤ 1/4 := by
    rw [trialRate,pow_one]
    exact one_div_le_one_div_of_le (by norm_num) hn
  obtain ⟨ha,hb⟩ := budget_min hc.pos hp hu
  refine ⟨ha.le.trans hb,?_⟩
  unfold rejectionBudget
  linarith only [mul_le_mul_of_nonneg_left (hh.trans hx) hp.le,
    mul_le_mul_of_nonneg_right hc.bounds.1 hu,mul_le_mul_of_nonneg_left hu' hp.le,hp]

theorem round_bias (hc : Clock N p) (hn : 4 ≤ (N:ℝ)) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 3) :
    0 ≤ (y+3*rejectionBudget N p u)/(1-pace N p) - y ∧
    (y+3*rejectionBudget N p u)/(1-pace N p) - y ≤ 12*p := by
  have he := rejection_upper hc hn hu hu'
  have hd : 0 < 1-pace N p := by linarith only [hc.decay.1]
  have hp := hc.positive
  have hl : 0 ≤ pace N p := by linarith only [hp,hc.bounds.1]
  constructor
  · rw [sub_nonneg,le_div_iff₀ hd]
    linarith only [he.1,mul_nonneg hy hl]
  rw [sub_le_iff_le_add,div_le_iff₀ hd]
  linarith only [he.2,mul_le_mul hy' hc.bounds.2 hl (by norm_num),
    mul_le_mul_of_nonneg_right hc.decay.1 hp.le]

theorem four_errors {z b c t g : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 12*p)
    (hg : 0 ≤ g) (hg' : g ≤ 3*t) :
    (z+c-g+b)^2 ≤ 4*(z^2+c^2+9*t^2+144*p^2) := by
  linarith only [sq_nonneg (z-c),sq_nonneg (g+b),sq_nonneg ((z+c)-(b-g)),
    pow_le_pow_left₀ hb hb' 2,pow_le_pow_left₀ hg hg' 2]

theorem square_budget (hn : 4 ≤ (N:ℝ)) (hp : 0 ≤ p) (hu : p ≤ trialRate N 2100) :
    4 * (p * trialRate N 2000 + p * trialRate N 1950 + 9*(p * trialRate N 2000 + p^2) + 144*p^2)
      ≤ p * trialRate N 1900 := by
  have h₁ : 1 ≤ (N:ℝ) := by linarith only [hn]
  have h₂ := rate_anti h₁ (by norm_num : 1950 ≤ 2000)
  have h₃ := hu.trans (rate_anti h₁ (by norm_num : 1950 ≤ 2100))
  have h₄ := large_rate_gap (m := 1900) (b := 1) (k := 1950) hn (by norm_num)
  rw [pow_one] at h₄
  have ht := hp.trans h₃
  linarith only [mul_le_mul_of_nonneg_left h₂ hp,mul_le_mul_of_nonneg_left h₃ hp,
    mul_le_mul_of_nonneg_left h₄ hp,mul_le_mul_of_nonneg_right hn (mul_nonneg hp ht),mul_nonneg hp ht]

end Scheme

end LinearCycles.ListChoice
end
