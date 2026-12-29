module

public import LinearCycles.FewBids
public import LinearCycles.BidSlack

/-! Local smallness bounds the number of possible internal cells. Independent sampling gives the required upper tail. -/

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

omit [Fintype E] in
theorem inner_rect (L : Finset (Cell E)) (W : Finset E) :
    innerOffers L W = rect L false W W := by
  ext q
  exact (inner_end false).trans mem_rect.symm

include g in
theorem Board.inside_count (hu : LocalSize src dst D W) :
    ((rect L false W W).card:ℝ) ≤ 2*D/10^12*W.card := by
  have hh : ∀ x ∈ W, ((lineAt (rect L false W W) false x).card:ℝ) ≤ 2*D/10^12 :=
    fun x _ => (Nat.cast_le.mpr (g.in_rect false x W W)).trans (hu _ _)
  have he := sum_le_sum hh
  rw [rect_sum,sum_const,nsmul_eq_mul,mul_comm] at he
  exact he

include g he a in
theorem Board.internal_tail (hw : W.Nonempty) (hu : LocalSize src dst D W) :
    (independent (bids L hr)).prob
      (fun z => K*W.card/500 ≤ ((innerOffers (offers L z) W).card:ℝ)) ≤
      exp (-(4*Q*W.card)) := by
  have hh : (1:ℝ) ≤ W.card := by exact_mod_cast card_pos.mpr hw
  have hk := a.pos
  have hm : r⁻¹*(rect L false W W).card ≤ K*W.card/10^6 := by
    have ht := mul_le_mul_of_nonneg_left (g.inside_count hu)
      (inv_nonneg.mpr (by linarith : 0 ≤ r))
    rw [← he]
    linarith only [ht,show 0 ≤ r⁻¹ * (rect L false W W).card from
      mul_nonneg (inv_nonneg.mpr (by linarith)) (Nat.cast_nonneg _)]
  refine le_trans (excess_bids hr (M := rect L false W W) (filter_subset _ _)
    (by have := card_pos.mpr hw; positivity) hm ?_) (a.weak hh)
  intro z hz
  rw [rect_sample,← inner_rect]
  exact hz

end LinearCycles.Cascade
end
