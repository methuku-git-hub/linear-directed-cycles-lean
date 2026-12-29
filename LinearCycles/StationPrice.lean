module

public import LinearCycles.StrongPowers

/-! The numerical margin in the bound for the contribution of one center. Counting all candidate pairs of incident arcs still leaves an exponential tail at additive tolerance N to the power minus twice the initial exponent. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites
variable {d J₀ D₂ F₀ : ℕ}

def stationPrice (N d : ℕ) := (3*(N:ℝ)^100)^2 * 10^10 * (36*cutoff N d)

theorem station_margin (he : Exponents J₀ d D₂ F₀) (hn : 200 ≤ N) :
    12*stationPrice N d*(N:ℝ)^20 ≤ cutoff N (2*J₀) := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have hv : 1 ≤ (N:ℝ) := by linarith
  have h₁ : (12:ℝ)*9*10^10*36 ≤ (N:ℝ)^7 :=
    le_trans (by norm_num : (12:ℝ)*9*10^10*36 ≤ 200^7) (pow_le_pow_left₀ (by norm_num) hu _)
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (N:ℝ)^(220+2*J₀))).trans
    (le_trans (pow_add (N:ℝ) 7 (220+2*J₀)).symm.le
      (pow_le_pow_right₀ hv (by have := he.first; omega : 7+(220+2*J₀) ≤ d)))
  rw [pow_add] at h₂
  unfold stationPrice cutoff
  field_simp
  linarith only [h₂]

end LinearCycles.Guards
end
