module

public import LinearCycles.CutColumnDrift
public import LinearCycles.EstimateMean

/-! Variation of the direct row price between two evaluations. Allow both the omission rules and the clipped score to change. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace RoundData
open Lists Scheme Limits
variable [Fintype V] {F : RoundData I V Ω} {q t : Item Ω}
    {c : Item Ω ⊕ Item Ω} {R U : Retained V} {i j l : I} {a : V × V}
    {x y : Proposals Ω} {v z : V} {w u : ℝ} {b : Bool}
    {κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {b' : Bool} {h : ℝ} {r e : Item Ω → ℝ} {g : Item Ω ⊕ Item Ω → ℝ}
namespace Ready
variable (hr : F.Ready)
include hr

theorem signal_le (hq : 0 < F.s.item q) : signalPrice F.D F.Y q ≤ 1 :=
  (le_add_of_nonneg_left (F.S.price_nn F.D F.B F.s.item F.N q)).trans
    (hr.enforced.cheap q hq).le

theorem clipped_price (hq : 0 < F.s.item q) (x : Proposals Ω) :
    0 ≤ F.clipped q x + signalPrice F.D F.Y q ∧
      F.clipped q x + signalPrice F.D F.Y q ≤ 2 :=
  ⟨add_nonneg (le_min zero_le_one (sum_nonneg fun _ _ => sq_nonneg _))
    (signal_nn hr.fixed.signal _ _),
    (add_le_add (min_le_left _ _) (hr.signal_le hq)).trans_eq (by norm_num)⟩

theorem direct_change (hq : 0 < F.s.item q)
    (hrate : ∀ R, F.S.Subrule F.D q R → |F.change b q R x - F.change b' q R y| ≤ u)
    (hclip : |F.clipped q x - F.clipped q y| ≤ h) :
    |F.direct b q x - F.direct b' q y| ≤ 3*u + 3*h := by
  have hf : |F.row b q x - F.row b' q y| ≤ u := hrate _ (F.S.sub_full _ _)
  have hu := (abs_nonneg _).trans hf
  have hp := hr.round.charge.pos
  rw [direct,direct,add_sub_add_comm]
  refine (abs_add_le _ _).trans (le_trans (b := u + (2*u+3*h)) (add_le_add ?_ ?_) (by linarith))
  · rw [← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (F.N:ℝ)^30),
      div_le_iff₀ (by positivity),← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_comm u]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr.affordable.factor_sum hq hp) hu)
    rw [Finset.sum_mul]
    exact sum_le_sum fun a _ => Charges.changes_by (F.S.factor_pos _ _ _ _).le
      (hrate _ (F.S.sub_keep _ _ _))
  refine (abs_sub_le _ (F.row b' q y * (F.clipped q x + signalPrice F.D F.Y q)) _).trans ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg (hr.clipped_price hq x).1,← mul_sub,add_sub_add_right_eq_sub,
    abs_mul,abs_of_nonneg (hr.row_bounds b' q y).1,mul_comm 2]
  exact add_le_add (mul_le_mul hf (hr.clipped_price hq x).2 (hr.clipped_price hq x).1 hu)
    (mul_le_mul (hr.row_bounds b' q y).2 hclip (abs_nonneg _) (by norm_num))

theorem discount_range (q : Item Ω) (c : Item Ω ⊕ Item Ω) :
    0 ≤ F.discount q c ∧ F.discount q c ≤ 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hr.drop_nn (F.S.interaction_nn _ _ _ _)))⟩

theorem col_range (b : Bool) (c : Item Ω ⊕ Item Ω) (x : Proposals Ω) :
    0 ≤ F.col b c x ∧ F.col b c x ≤ 6 := by
  have hh : 0 ≤ c.elim (fun t => F.row b t x) (fun t => F.row true t x) ∧
      c.elim (fun t => F.row b t x) (fun t => F.row true t x) ≤ 3 := by
    cases c <;> exact hr.row_bounds _ _ _
  have hb := hr.increase c
  have hl := zero_le_one.trans (hb.low x)
  exact ⟨mul_nonneg hh.1 hl,(mul_le_mul hh.2 (hb.high x) hl (by norm_num)).trans_eq (by norm_num)⟩

end Ready
end RoundData

end LinearCycles.ListChoice
end
