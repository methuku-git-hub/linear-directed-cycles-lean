module

public import LinearCycles.ColumnEffects

/-! Charge changes of the two versions of the cut to the same function, plus a weak bill for the interpolated version. -/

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
variable {H : Finset V} {o : Option (Ω j)} {W : Item Ω → ℝ}
variable {B₁ : ℕ}


def testWeight (F : RoundData I V Ω) (i j : I) (o : Option (Ω j)) :=
  ∑ q, family F.s.item i q * F.testCost q j o

def valueCost (F : RoundData I V Ω) (i : I) (κ : Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (j : I) (o : Option (Ω j)) :=
  54*F.closeWeight i j o + 48*F.testWeight i j o + 36*F.colCost i κ j o

namespace Ready
variable (hr : F.Ready)
include hr

theorem close_nn (i j : I) (o : Option (Ω j)) : 0 ≤ F.closeWeight i j o :=
  sum_nonneg fun q _ => mul_nonneg (hr.family_nn i q) (by unfold Law.flag; split <;> norm_num)

theorem test_weight_nn (i j : I) (o : Option (Ω j)) : 0 ≤ F.testWeight i j o :=
  sum_nonneg fun q _ => mul_nonneg (hr.family_nn i q) (hr.test_nn _ _ _)

theorem value_cost_nn (i : I) (κ : Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (j : I) (o : Option (Ω j)) : 0 ≤ F.valueCost i κ j o := by
  have h₁ := hr.close_nn i j o
  have h₂ := hr.test_weight_nn i j o
  have := hr.col_nn i κ j o
  unfold valueCost
  positivity

theorem value_jump (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ)
    (b : Bool) (r : Item Ω → (j : I) → Option (Ω j) → ℝ)
    (hc : ∀ q R, F.S.Subrule F.D q R → FromRest (F.change b q R) (fun j o => 3 * r q j o)) :
    FromRest (F.value i κ b) (fun j o =>
      54*(∑ q, family F.s.item i q * r q j o) + 48*F.testWeight i j o + 36*F.colCost i κ j o) := by
  intro j x o
  refine (hr.value_change (r := fun q => 3*r q j o) (e := fun q => 16*F.testCost q j o)
    (g := fun c => c.elim (fun q => 3*r q j o) (fun t => 6*F.globalCost t j o)) hi hk
    (fun q R h => hc q R h j x o) (fun q => hr.clipped_jump q j x o) ?_).trans ?_
  · intro c
    cases c with
    | inl q =>
      simp only [col,boost,Sum.elim_inl,mul_one]
      exact hc q _ (F.S.sub_full _ q) j x o
    | inr t => exact hr.global_jump b t j x o
  dsimp only [testWeight,colCost]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  have hh : (F.old i).net.altCol κ (.inl q) ≤ 1 * family F.s.item i q := Charges.alt_le hk.1 _
  have he : 0 ≤ 3 * r q j o := (abs_nonneg _).trans (hc q _ (F.S.sub_full _ q) j x o)
  linarith only [mul_le_mul_of_nonneg_right hh he]

theorem hard_cost_jump (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ) :
    FromRest (F.value i κ false) (F.valueCost i κ) :=
  hr.value_jump hi hk false (fun q j => Law.flag (F.S.closeOffer F.D q j))
    fun _ _ h => hard_jump hr.round.geo.order h.2 (hr.round.toPrepared.floor h.2 h.1)

theorem mixed_cost_jump (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ) :
    FromRest (F.value i κ true) (fun j o =>
      F.valueCost i κ j o + 162 * F.N * F.weakBill i j o) := by
  intro j x o
  refine (hr.value_jump hi hk true (F.S.movement F.D F.T F.N)
    (fun _ _ h => mixed_jump hr.round.geo.order h.2 (hr.round.toPrepared.floor h.2 h.1)
      hr.round.pins hr.round.charge.pos) j x o).trans ?_
  dsimp only [valueCost]
  linarith only [hr.pay_family i j o]

end Ready
end RoundData

end LinearCycles.ListChoice
end
