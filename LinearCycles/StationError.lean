module

public import LinearCycles.StationPrice

/-! Absorb the two polynomial errors in the strong-pair estimate at the original exponent. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites
variable {J₀ : ℕ}

theorem pair_slack (hn : 200 ≤ N) (hj : 10^6 ≤ J₀) :
    400*10^10*cutoff N (5*J₀) + cutoff N (2*J₀) ≤ cutoff N J₀ := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have hv : 1 ≤ (N:ℝ) := by linarith
  have h₀ : (400:ℝ)*10^10 ≤ (N:ℝ)^(3*J₀) :=
    le_trans (by norm_num : (400:ℝ)*10^10 ≤ 200^6)
      ((pow_le_pow_left₀ (by norm_num) hu 6).trans (pow_le_pow_right₀ hv (by omega)))
  have h₁ : 2 ≤ (N:ℝ)^J₀ := (by linarith : (2:ℝ) ≤ N).trans (le_self_pow₀ hv (by omega))
  have h₂ : 400*10^10*cutoff N (5*J₀) ≤ cutoff N (2*J₀) := by
    unfold cutoff
    rw [show 5*J₀ = 3*J₀+2*J₀ by omega,pow_add]
    field_simp
    exact h₀
  refine (add_le_add h₂ le_rfl).trans ?_
  rw [← two_mul]
  unfold cutoff
  rw [show 2*J₀ = J₀+J₀ by omega,pow_add]
  field_simp
  exact h₁

end LinearCycles.Guards
end
