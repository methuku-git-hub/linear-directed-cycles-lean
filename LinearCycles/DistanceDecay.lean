module

public import LinearCycles.SharedVisits

/-! Two global estimates for the decay function. The multiplicative constant is independent of the scheme, round and graph. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
open Pieces (psi)
open Filter

theorem psi_near {t m : ℝ} (ht : 0 ≤ t) (hm : m = 0 ∨ 16 ≤ m) (he : t ≤ 16*m) :
    psi m ^ 9 ≤ psi t := by
  rcases hm with rfl|hm
  · have : t = 0 := by linarith
    simp [this,psi]
  have hc : 1+t ≤ (1+m)^2 := by nlinarith only [hm,he]
  have hp := log_le_log (by positivity : 0 < 1+t) hc
  rw [log_pow] at hp
  push_cast at hp
  have hl := log_nonneg (by linarith : 1 ≤ 1+t)
  rw [psi,psi,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [pow_le_pow_left₀ hl hp 2,sq_nonneg (log (1+m))]

theorem decay_exists : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → exp (-t/2) ≤ C * psi t ^ 13 := by
  have hs := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/52)
  obtain ⟨a,ha⟩ := eventually_atTop.1 hs
  let M := max a 2
  have hm : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right a 2)
  refine ⟨exp (13 * log M ^ 2), one_le_exp_iff.mpr (by positivity),fun t ht => ?_⟩
  rw [psi,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  by_cases he : 1+t ≤ M
  · have hl := log_nonneg (by linarith : 1 ≤ 1+t)
    linarith only [ht,pow_le_pow_left₀ hl (log_le_log (by positivity) he) 2]
  have hg := ha (1+t) ((le_max_left a 2).trans (le_of_not_ge he))
  simp only [rpow_natCast,rpow_one,norm_eq_abs,abs_of_nonneg (sq_nonneg (log (1+t))),
    abs_of_nonneg (by positivity : 0 ≤ 1+t)] at hg
  have hh := (le_max_right a 2).trans (le_of_not_ge he)
  linarith only [hg,hh,sq_nonneg (log M)]

def decayCost := Classical.choose decay_exists

theorem decay_large : 1 ≤ decayCost := (Classical.choose_spec decay_exists).1

theorem psi_far {t : ℝ} (ht : 0 ≤ t) : exp (-t/2) ≤ decayCost * psi t ^ 13 :=
  (Classical.choose_spec decay_exists).2 t ht

end Scheme

end LinearCycles.ListChoice
end
