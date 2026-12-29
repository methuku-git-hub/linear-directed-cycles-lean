module

public import LinearCycles.BigPairs

/-! Sum the large-rectangle tails at a given center and bound the number of variables touching any witness. -/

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

include g he a in
theorem Board.too_few (hd : 1 ≤ D) (b : Bool) (v : V) :
    (independent (bids L hr)).prob (tooFew src dst L K D b v) ≤ exp (-(4*Q*D)) :=
  tests_union _ (bigPairs src dst D b v) _ (failsRect L K b) (fun _ h => h)
    (fun _ ht => g.failure hr he a ht) (g.big_count b v) (a.cost hd)

theorem large_of_pass (h : ∀ b v, ¬tooFew src dst L K D b v z) :
    Large src dst (offers L z) K D := by
  intro b v A B ha hb hA hB
  exact le_of_not_gt (fun hh => h b v ⟨(A,B),mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_powerset.mpr ha,mem_powerset.mpr hb⟩,hA,hB⟩,hh⟩)

def along (L : Finset (Cell E)) (W : Finset E) (b : Bool) :=
  L.filter fun q => endAt b q ∈ W

include g in
theorem Board.along_count (b : Bool) (W : Finset E) :
    ((along L W b).card:ℝ) ≤ 22/10*D*W.card := by
  have hh := sum_le_sum (s := W) (fun x _ => g.line b x)
  rw [← Nat.cast_sum,end_sum,sum_const,nsmul_eq_mul,mul_comm] at hh
  exact hh

include g in
theorem Board.touch_count (W : Finset E) :
    ((touching L W).card:ℝ) ≤ 5*D*W.card := by
  have hu : touching L W ⊆ along L W false ∪ along L W true := by
    intro q hq
    obtain ⟨ho,hh⟩ := mem_touching.mp hq
    exact mem_union.mpr (hh.imp (fun hx => mem_filter.mpr ⟨ho,hx⟩)
      (fun hy => mem_filter.mpr ⟨ho,hy⟩))
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hu).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  have hd := g.degree.pos
  linarith only [hh,g.along_count false W,g.along_count true W,
    show 0 ≤ D*W.card by positivity]

end LinearCycles.Cascade
end
