module

public import LinearCycles.WitnessEvent

/-! A fixed nonempty locally small witness fails with probability at most exp(−Q times its size). -/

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
variable [Fintype E] {V : Type} {src dst : E → V} {v : V}
variable (g : Board src dst m₀ L D)
variable (he : r⁻¹ * D = K) (a : Slack K Q k)
variable (C : Rules ↥L (fun _ : ↥L => Bool))
  (hread : C.reads id) (hcost : ∀ i, C.expected (bids L hr) i ≤ r⁻¹/10^6)

theorem four_tail {Ω : Type} [Fintype Ω] (P : Law Ω) {A B C D : Ω → Prop}
    {u : ℝ} (hu : 1 ≤ u)
    (ha : P.prob A ≤ exp (-(4*u))) (hb : P.prob B ≤ exp (-(4*u)))
    (hc : P.prob C ≤ exp (-(4*u))) (hd : P.prob D ≤ exp (-(4*u))) :
    P.prob (fun x => A x ∨ B x ∨ C x ∨ D x) ≤ exp (-u) := by
  have h₁ := (P.prob_union C D).trans (add_le_add hc hd)
  have h₂ := (P.prob_union B _).trans (add_le_add hb h₁)
  have h₃ := (P.prob_union A _).trans (add_le_add ha h₂)
  have he : 4 ≤ exp (3*u) := by linarith [add_one_le_exp (3*u)]
  have hh := mul_le_mul_of_nonneg_right he (exp_pos (-(4*u))).le
  rw [← exp_add,show 3*u + -(4*u) = -u by ring] at hh
  exact h₃.trans (by linarith only [hh])

include g a he hread hcost in
theorem Board.witness_tail (hw : W.Nonempty) (hu : LocalSize src dst D W) :
    (independent (bids L hr)).prob (witnessFail C m₀ K k W) ≤ exp (-(Q*W.card)) := by
  have hh : (1:ℝ) ≤ W.card := by exact_mod_cast card_pos.mpr hw
  unfold witnessFail
  apply four_tail _ (one_le_mul_of_one_le_of_one_le a.charge hh)
  · rw [← mul_assoc]
    exact g.many_short hr he a hw false
  · rw [← mul_assoc]
    exact g.many_short hr he a hw true
  · rw [← mul_assoc]
    exact g.saturation_tail hr he a C hread hcost hw
  rw [← mul_assoc]
  exact g.internal_tail hr he a hw hu

end LinearCycles.Cascade
end
