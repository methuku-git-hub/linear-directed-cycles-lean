module

public import LinearCycles.SaturationEvent

/-! The expected incidence hypothesis and the number of incident variables suffice for the exponential loss bound. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Allocation Sampling
variable {I : Type} [Fintype I] [DecidableEq I] (C : Rules I (fun _ : I => Bool))
  {J : Finset I} {y : I → Bool} {s : C.Id → ℝ} {K Q D r : ℝ}

variable (P : ∀ _ : I, Law Bool) (hr : C.reads id)
  (he : ∀ i, C.expected P i ≤ r⁻¹/10^6) (a : Slack K Q k)

include hr he a in
theorem danger_tail {u : ℝ} (hu : 1 ≤ u) (hm : r⁻¹ * J.card ≤ 5*K*u) :
    (independent P).prob (danger C J (K*u/2000) k) ≤ exp (-(4*Q*u)) := by
  have hk := a.rank
  have hp := a.pos
  have hp' : 0 < u := by linarith
  refine le_trans (risk_prob C.uses P C.uses C.fee (mark J) C.nn hr
    (fun _ _ h => h) (mark_nn _) (by positivity) (by positivity) ?_) (a.penalty hu)
  rw [mark_sum]
  have hh := sum_le_sum (s := J) (fun i _ => he i)
  rw [sum_const,nsmul_eq_mul] at hh
  change (∑ i ∈ J, C.expected P i) ≤ _
  linarith only [hm,hh,show 0 ≤ K*u by positivity]

end LinearCycles.Cascade
end
