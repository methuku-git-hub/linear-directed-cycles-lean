module

public import LinearCycles.BidCount

/-! Two direct consequences of the independent count bound for shortages and internal offers. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Sampling Allocation
variable {L M : Finset (Cell E)} {r K D Q : ℝ} (hr : 1 ≤ r)
  {b : Bool} {m₀ : E → Prop} {A B : Finset E}
  {z : ↥L → Bool} {q : Cell E}

theorem smaller_event {Ω : Type} [Fintype Ω] (p : Law Ω) {A B : Ω → Prop}
    (h : ∀ x, A x → B x) : p.prob A ≤ p.prob B := by
  apply Law.mono
  intro x
  by_cases ha : A x
  · simp [ha,h x ha]
  by_cases hb : B x <;> simp [ha,hb]

variable {G : (↥L → Bool) → Prop}

theorem few_bids (hm : M ⊆ L) (ht : 0 < Q) (he : r⁻¹ * M.card ≤ 3*Q)
    (hg : ∀ z, G z → ((M ∩ offers L z).card:ℝ) + 15/100*Q ≤ r⁻¹ * M.card) :
    (independent (bids L hr)).prob G ≤ 2 * exp (-(Q/10000)) := by
  have hh := bid_deviation hr hm (by positivity : 0 < 3*Q) he
  refine le_trans (le_trans (smaller_event _ ?_) hh)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num))
  intro z hz
  apply lt_abs.mpr
  right
  linarith only [ht,hg z hz]

theorem excess_bids (hm : M ⊆ L) (ht : 0 < Q) (he : r⁻¹ * M.card ≤ Q/10^6)
    (hg : ∀ z, G z → Q/500 ≤ ((M ∩ offers L z).card:ℝ)) :
    (independent (bids L hr)).prob G ≤ 2 * exp (-(Q/10^6)) := by
  have hh := bid_deviation hr hm (by positivity : 0 < Q/100) (by linarith)
  rw [show Q/100/10000 = Q/10^6 by ring] at hh
  refine le_trans (smaller_event _ ?_) hh
  intro z hz
  apply lt_abs.mpr
  left
  linarith only [ht,he,hg z hz]

end LinearCycles.Cascade
end
