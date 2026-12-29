module

public import LinearCycles.RareMix

/-! The interpolation error is small compared with the round rate, uniformly over families. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v z : V} {N : ℕ}
    {s : State I V Ω} {T : I → V → ℝ} {p : ℝ} {Λ : ∀ i, Law (Option (Ω i))}
    {x : Proposals Ω} {B C : V → ℝ} {θ u : ℝ} {q : Item Ω}
    {P : Law (Proposals Ω)}

theorem ChargeScale.end_count (hn : ChargeScale N) : endCount N ≤ (N:ℝ) := by
  have ht : 0 ≤ endCount N := by unfold endCount; positivity
  linarith only [ht,hn.load]

theorem ChargeScale.allowance_lower (hn : ChargeScale N) : (N:ℝ)⁻¹ ≤ allowance N := by
  rw [← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le (by linarith only [hn.four]) (by norm_num)

theorem ChargeScale.mix_rate (hn : ChargeScale N) (hp : 0 ≤ p) (hu : p ≤ trialRate N 2100)
    (hm : 0 ≤ u) (he : (allowance N ^ 2/2)*u ≤ (p * endCount N)^2) :
    u ≤ p * trialRate N 2000 := by
  have ht := hn.pos
  have h₁ := pow_le_pow_left₀ (by positivity) hn.allowance_lower 2
  have h₂ := pow_le_pow_left₀ (by unfold endCount; positivity)
    (mul_le_mul_of_nonneg_left hn.end_count hp) 2
  have h₃ : ((N:ℝ)^2)⁻¹*u ≤ 2*(p*(N:ℝ))^2 := by
    rw [inv_pow] at h₁
    linarith only [h₂,he,mul_le_mul_of_nonneg_right h₁ hm]
  rw [inv_mul_le_iff₀ (by positivity)] at h₃
  have h₄ := Scheme.rate_gap (m := 2000) (b := 4) (d := 2100) hn.four (by norm_num)
  refine h₃.trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₄ hp,
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ p*(N:ℝ)^4),
    show 0 ≤ p^2*(N:ℝ)^4 by positivity]

theorem Trial.rare [Fintype V] (ha : D.Trial s p) (ht : D.Pins T N) (hs : D.Short N)
    (hc : ChargeScale N) (hl : ha.Sparse) (hu : p ≤ trialRate N 2100) (i : I) :
    (independent ha.law).mean (D.mixing T N i) ≤ p * trialRate N 2000 :=
  hc.mix_rate ha.pos.le hu ((independent ha.law).ge_zero fun x => (D.mix_range T N i x).1)
    (ha.mix_mean ht hs hc hl i)

end Lists

end LinearCycles.ListChoice
end
