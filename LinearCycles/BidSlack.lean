module

public import LinearCycles.TestsUnion

/-! A single comparison between the offer rate, the local lemma exponent and the rank of the allocation rules controls all four tails. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

variable {Q K u : ℝ}

structure Slack (K Q : ℝ) (k : ℕ) : Prop where
  charge : 1 ≤ Q
  rank : 0 < k
  enough : 10^30*Q*(k:ℝ)^2 ≤ K

namespace Slack
variable (a : Slack K Q k)
include a

theorem scale : 10^30*Q ≤ K := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast a.rank
  have hq := a.charge
  exact le_trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ h)) a.enough

theorem pos : 0 < K := by linarith only [a.charge,a.scale]

theorem cost (h : 1 ≤ u) : 5*u+1+4*Q*u ≤ K*u/10^28 := by
  have hu : 0 ≤ u := by linarith
  linarith only [h,mul_le_mul_of_nonneg_right a.charge hu,mul_le_mul_of_nonneg_right a.scale hu]

theorem weak (h : 1 ≤ u) : 2*exp (-(K*u/10^6)) ≤ exp (-(4*Q*u)) := by
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hh := a.cost h
  linarith only [hh,h,show 0 ≤ K*u from mul_nonneg a.pos.le (by linarith)]

theorem penalty (h : 1 ≤ u) :
    exp (-((K*u/2000)/(2*((k:ℝ)^2*1)))) ≤ exp (-(4*Q*u)) := by
  have hp := a.rank
  rw [exp_le_exp,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  have hn : 0 ≤ u := by linarith
  linarith only [mul_le_mul_of_nonneg_right a.enough hn,
    show 0 ≤ Q*u*(k:ℝ)^2 from mul_nonneg (mul_nonneg (by linarith [a.charge]) hn) (sq_nonneg _)]

end Slack

end LinearCycles.Cascade
end
