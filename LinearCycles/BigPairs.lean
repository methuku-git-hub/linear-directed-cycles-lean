module

public import LinearCycles.FewBids
public import LinearCycles.BidSlack

/-! The loss allowance still leaves enough cells in a large rectangle to obtain a uniform lower tail before taking the union at a center. -/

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

def bigPairs (src dst : E → V) (D : ℝ) (b : Bool) (v : V) :=
  ((fiber src dst b v).powerset ×ˢ (fiber src dst (!b) v).powerset).filter
    fun p => tiny D ≤ (p.1.card:ℝ) ∧ 4/10*D ≤ (p.2.card:ℝ)

def failsRect (L : Finset (Cell E)) (K : ℝ) (b : Bool) (t : Finset E × Finset E)
    (z : ↥L → Bool) := ((rect (offers L z) b t.1 t.2).card:ℝ) < K*t.1.card/5

def tooFew (src dst : E → V) (L : Finset (Cell E)) (K D : ℝ) (b : Bool) (v : V)
    (z : ↥L → Bool) := ∃ t ∈ bigPairs src dst D b v, failsRect L K b t z

include g in
theorem Board.big_count (b : Bool) (v : V) :
    ((bigPairs src dst D b v).card:ℝ) ≤ exp (5*D) := by
  refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) ?_
  rw [card_product,Nat.cast_mul]
  refine (mul_le_mul (pow_card _) (pow_card _) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [g.degree.upper b v,g.degree.upper (!b) v,g.degree.pos]

include g he a in
theorem Board.failure {t : Finset E × Finset E} (ht : t ∈ bigPairs src dst D b v) :
    (independent (bids L hr)).prob (failsRect L K b t) ≤ 2 * exp (-(K*D/10^28)) := by
  obtain ⟨hs,ha,hb⟩ := mem_filter.mp ht
  have hu := mem_powerset.mp (mem_product.mp hs).1
  have hv := mem_powerset.mp (mem_product.mp hs).2
  have hd := g.degree.pos
  unfold tiny at ha
  have hn : 0 < (t.1.card:ℝ) := lt_of_lt_of_le (by positivity) ha
  have hh : ∀ x ∈ t.1, (1/5+15/100)*D+D/1000 ≤
      ((t.2 ∩ fiber src dst (!b) (port src dst b x)).card:ℝ) := by
    intro x hx
    rw [mem_fiber.mp (hu hx),inter_eq_left.mpr hv]
    linarith
  have hp := g.underflow hr he a.pos (card_pos.mp (Nat.cast_pos.mp hn)) hh
  refine le_trans (le_trans (smaller_event _ ?_) hp)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
  · intro z hz
    unfold failsRect at hz
    linarith only [hz]
  linarith only [mul_le_mul_of_nonneg_left ha a.pos.le]

end LinearCycles.Cascade
end
