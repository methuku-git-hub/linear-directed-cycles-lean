module

public import LinearCycles.BlockingConflict

/-! Power comparisons for blocking. A pointwise bound on the number of end sites met by any single list suffices for the target estimate. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

open Filter Sampling

def endCount (N : ℕ) := (N:ℝ)^((1:ℝ)/10000)
def peak (N : ℕ) := 2*(N:ℝ)^(-(9:ℝ)/1000)
def bulkPeak (N : ℕ) := (N:ℝ)^(-(10:ℝ))
def strongPeak (N : ℕ) := (N:ℝ)^(-(8:ℝ))
def totalPeak (N : ℕ) := 4*(N:ℝ)^(-(1:ℝ)/1000)

structure FinalScale (N : ℕ) : Prop where
  positive : 1 ≤ N
  one : totalPeak N ≤ 1
  single : endCount N * peak N + (N:ℝ)^2 * bulkPeak N ≤ blockerCap N
  target : (N:ℝ)^2 * strongPeak N + endCount N * totalPeak N ≤ incomingCap N
  budget : FinalBudget (9999+1) N

theorem final_scale : ∀ᶠ N in atTop, FinalScale N := by
  filter_upwards [eventually_ge_atTop 1,final_budget (9999+1) le_rfl,
    scale_compare 4 (by norm_num : -(1:ℝ)/1000 < 0),
    scale_compare 4 (by norm_num : (1:ℝ)/10000 + (-9/1000) < -7/1000),
    scale_compare 2 (by norm_num : (2:ℝ)+(-10) < -7/1000),
    scale_compare 2 (by norm_num : (2:ℝ)+(-8) < -8/10000),
    scale_compare 8 (by norm_num : (1:ℝ)/10000 + (-1/1000) < -8/10000)]
    with N hn h₁ h₂ h₃ h₄ h₅ h₆
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [rpow_zero] at h₂
  rw [rpow_add hp] at h₃ h₄ h₅ h₆
  rw [rpow_two] at h₄ h₅
  refine ⟨hn,h₂,?_,?_,h₁⟩
  · unfold endCount peak bulkPeak blockerCap
    linarith only [h₃,h₄]
  unfold strongPeak endCount totalPeak incomingCap
  linarith only [h₅,h₆]

namespace Lists
variable (D : Lists I V Ω) (P : ∀ i, Law (Ω i)) {i j : I} {v : V}
    {q : Ω j} {a : Ω i}

structure Last (D : Lists I V Ω) (P : ∀ i, Law (Ω i)) (N : ℕ) : Prop where
  length : ∀ i a, ((D.sites i a).card:ℝ) ≤ (N:ℝ)^2
  ends : ∀ i j q, (((D.sites j q).filter (· ∈ D.ends i)).card:ℝ) ≤ endCount N
  peak : ∀ i v, D.hit P i v ≤ peak N
  bulk : ∀ i v, v ∉ D.ends i → D.hit P i v ≤ bulkPeak N
  total : ∀ v, D.total P v ≤ totalPeak N
  strong : ∀ v, D.strongTotal P v ≤ strongPeak N

end Lists

end LinearCycles.ListChoice
end
