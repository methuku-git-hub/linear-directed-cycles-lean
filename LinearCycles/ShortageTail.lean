module

public import LinearCycles.MustBids
public import LinearCycles.BidSlack

/-! A union over subsets bounds the chance of a shortage on at least one twentieth of the witness in a fixed role. -/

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

def shortages (L : Finset (Cell E)) (m₀ : E → Prop) (K : ℝ) (W : Finset E) (b : Bool)
    (z : ↥L → Bool) := (W.card:ℝ)/20 ≤ ((W.filter (short (offers L z) m₀ K b)).card:ℝ)

include g he a in
theorem Board.many_short (hw : W.Nonempty) (b : Bool) :
    (independent (bids L hr)).prob (shortages L m₀ K W b) ≤ exp (-(4*Q*W.card)) := by
  let M := W.powerset.filter fun A => (W.card:ℝ)/20 ≤ A.card
  have hw' : (1:ℝ) ≤ W.card := by exact_mod_cast card_pos.mpr hw
  refine tests_union _ M _ (fun A z => ∀ x ∈ A, short (offers L z) m₀ K b x)
    (T := K*W.card/10^28) (D := W.card) ?_ ?_ ?_ ?_
  · intro z hz
    exact ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),hz⟩,
      fun _ hx => (mem_filter.mp hx).2⟩
  · intro A ha
    have hh := (mem_filter.mp ha).2
    have hn : 0 < (A.card:ℝ) := by linarith only [hh,hw']
    refine (g.shortage hr he a.pos b (card_pos.mp (Nat.cast_pos.mp hn))).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hh a.pos.le,
      show 0 ≤ K*W.card from mul_nonneg a.pos.le (Nat.cast_nonneg _)]
  · exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (pow_card W)
  linarith only [a.cost hw',hw']

end LinearCycles.Cascade
end
