module

public import LinearCycles.MultiplierResidual

/-! Uniform error bounds for the replacement of the centered numerator and for the pair of multipliers. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
open Lists
variable {N : ℕ} {p θ A : ℝ}

theorem large_rate_gap {k m b : ℕ} (hn : 4 ≤ (N:ℝ)) (he : m+b+5 ≤ k) :
    320*(N:ℝ)^b * trialRate N k ≤ trialRate N m := by
  have hv : 16 ≤ (N:ℝ)^2 := by nlinarith
  have ht : 0 ≤ trialRate N k := by unfold trialRate; positivity
  have hh := rate_gap (m := m) (b := b+2) (d := k) hn (by omega)
  rw [pow_add] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (N:ℝ)^b * trialRate N k)]

theorem factor_residual (hn : 4 ≤ (N:ℝ)) (ht : 0 ≤ θ) (hp : θ ≤ p) (hu : p ≤ trialRate N 2100) :
    18*(p * trialRate N 2000) + 8*(4*θ*(N:ℝ)^2)^2 ≤ p * trialRate N 1950 := by
  have hp' := ht.trans hp
  have h₁ := large_rate_gap (m := 1950) (b := 0) (k := 2000) hn (by norm_num)
  have h₂ := large_rate_gap (m := 1950) (b := 4) (k := 2100) hn (by norm_num)
  have h₃ : θ^2 ≤ p*trialRate N 2100 := by rw [sq]; exact mul_le_mul hp (hp.trans hu) ht hp'
  have hv : 0 ≤ trialRate N 2000 := by unfold trialRate; positivity
  have hx := hp'.trans hu
  rw [pow_zero,mul_one] at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ hp',mul_le_mul_of_nonneg_left h₂ hp',
    mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (N:ℝ)^4),
    show 0 ≤ p * trialRate N 2000 by positivity,
    show 0 ≤ p * (N:ℝ)^4 * trialRate N 2100 by positivity]

theorem factor_cross_error (hn : 4 ≤ (N:ℝ)) (hp : 0 ≤ p) :
    6*(p * trialRate N 2000) + 81*(p * trialRate N 200) ≤ p * trialRate N 100 := by
  have he := large_rate_gap (m := 100) (b := 0) (k := 200) hn (by norm_num)
  have ht := rate_anti (N := N) (by linarith only [hn]) (by norm_num : 200 ≤ 2000)
  have hv : 0 ≤ trialRate N 200 := by unfold trialRate; positivity
  rw [pow_zero,mul_one] at he
  linarith only [mul_le_mul_of_nonneg_left he hp,mul_le_mul_of_nonneg_left ht hp,mul_nonneg hp hv]

theorem mean_cross {O : Type} [Fintype O] (P : Law O) {f g t u : O → ℝ} {e z : ℝ}
    (hf : ∀ x, |f x - 1| ≤ 9 * t x) (hg : ∀ x, |g x - 1| ≤ 9 * u x)
    (h₁ : P.mean f ≤ 1+3*e) (h₂ : P.mean g ≤ 1+3*e)
    (hh : P.mean (fun x => t x * u x) ≤ z) :
    P.mean (fun x => f x * g x) ≤ 1 + 6*e + 81*z := by
  have hx (x) : f x * g x ≤ (f x + g x - 1) + 81 * (t x * u x) := by
    have he := mul_le_mul (hf x) (hg x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))
    rw [← abs_mul] at he
    linarith only [(le_abs_self _).trans he]
  have he := P.mono hx
  rw [Law.plus,Law.minus,Law.plus,Law.mean_const,Law.scale] at he
  linarith only [h₁,h₂,he,hh]

end Scheme

end LinearCycles.ListChoice
end
