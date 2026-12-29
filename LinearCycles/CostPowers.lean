module

public import LinearCycles.CostFluctuation

/-! An explicit sufficient gap between the exponent in the maximum change and those in the mean and activation rate. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
open Filter Sampling
variable {N : ℕ} {p : ℝ}
variable {A B m : ℕ}

theorem budget_gap (hn : 4 ≤ (N:ℝ)) (hm : A+B+214 ≤ m) :
    12 * (N:ℝ)^A * (N:ℝ)^B * (N:ℝ)^212 ≤ (N:ℝ)^m := by
  have h₁ : (1:ℝ) ≤ N := by linarith
  have h₂ : (12:ℝ) ≤ (N:ℝ)^2 := by nlinarith only [hn]
  refine le_trans ?_ (pow_le_pow_right₀ h₁ hm)
  rw [pow_add,pow_add,show (N:ℝ)^214 = (N:ℝ)^212 * (N:ℝ)^2 from pow_add _ 212 2]
  linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity :
    0 ≤ (N:ℝ)^A * (N:ℝ)^B * (N:ℝ)^212)]

theorem cost_powers (hn : 4 ≤ (N:ℝ)) (hm : A+B+214 ≤ m) :
    exponent N * (4*(2 * trialRate N m * (trialRate N B * (N:ℝ)^A) +
      trialRate N m * precision N (trialRate N B))) ≤ (precision N (trialRate N B))^2 := by
  have h₁ : (1:ℝ) ≤ N := by linarith
  have hp : 0 < (N:ℝ) := by linarith
  have h₀ : precision N (trialRate N B) ≤ trialRate N B * (N:ℝ)^A := by
    have hh : 0 ≤ trialRate N B := by unfold trialRate; positivity
    exact (div_le_self hh (one_le_pow₀ h₁)).trans (le_mul_of_one_le_right hh (one_le_pow₀ h₁))
  refine le_trans (b := exponent N * (12 * trialRate N m * (trialRate N B * (N:ℝ)^A))) ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (by unfold exponent; positivity)
    linarith only [mul_le_mul_of_nonneg_left h₀ (by unfold trialRate; positivity : 0 ≤ trialRate N m)]
  have hh := budget_gap hn hm
  unfold exponent precision trialRate
  field_simp
  linarith only [hh]

theorem CostControl.of_powers {P : ∀ i, Law (Option (Ω i))} {S : Finset I}
    {G : (∀ i, Option (Ω i)) → ℝ} {f : ∀ i, Option (Ω i) → ℝ}
    (hn : ChargeScale N) (hm : A+B+214 ≤ m) (hd : DependsOn P S G) (hf : FromRest G f)
    (hb : ∀ i a, f i a ≤ trialRate N m)
    (he : (∑ i, (P i).mean (f i)) ≤ trialRate N B * (N:ℝ)^A) :
    CostControl P N (trialRate N B) S G := by
  have := hn.pos
  exact ⟨hd,f,_,_,hf,hb,by unfold trialRate; positivity,he,by unfold trialRate; positivity,
    cost_powers hn.four hm⟩

end Lists

end LinearCycles.ListChoice
end
