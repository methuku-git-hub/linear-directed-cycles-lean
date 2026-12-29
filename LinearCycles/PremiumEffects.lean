module

public import LinearCycles.ClippedEffects
public import LinearCycles.EndInitial
public import LinearCycles.EndOscillation

/-! Single-coordinate changes at second columns. The old premium is at least one, so its absolute sensitivity also controls its relative change. -/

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


abbrev eCost (F : RoundData I V Ω) :=
  F.D.sensitivity F.s F.T (F.p^4) (steepness F.N F.d) (priceScale F.N F.K) F.τ

def globalCost (F : RoundData I V Ω) (q : Item Ω) (j : I) (o : Option (Ω j)) :=
  F.zCost q j o + F.eCost q.1 j o

namespace Ready
variable (hr : F.Ready)
include hr

theorem e_nn (i j : I) (o : Option (Ω j)) : 0 ≤ F.eCost i j o :=
  sensitivity_nn hr.round.pins F.s _ hr.endScale.nn (by unfold priceScale; positivity) _ _ _ _

theorem global_nn (q : Item Ω) (j : I) (o : Option (Ω j)) : 0 ≤ F.globalCost q j o :=
  add_nonneg (hr.z_nn q _ _) (hr.e_nn _ _ _)

theorem e_mean (i : I) :
    ∑ j, (F.trial.law j).mean (F.eCost i j) ≤ (F.N:ℝ)^(5*F.K)*F.p := by
  have hm : 0 ≤ priceScale F.N F.K := by unfold priceScale; positivity
  have he := F.trial.expected_sensitivity hr.round.pins hr.endScale hr.round.capped hm F.τ
    (F.p^4) i
  rw [mul_comm _ F.p]
  refine he.trans (mul_le_mul (mul_le_of_le_one_right F.trial.pos.le hr.endScale.surcharge_le)
    ?_ (sub_nonneg.mpr (hr.base _)) F.trial.pos.le)
  have hu : F.Γ i ≤ 1 + priceScale F.N F.K := (hr.round.pins.premium_range _ _ hm _ i).2
  change F.Γ i - 1 ≤ priceScale F.N F.K
  linarith only [hu]

theorem e_total (ht : F.Margin B₁) (j : I) (o : Option (Ω j)) :
    ∑ i, F.eCost i j o ≤ (F.N:ℝ)^(5*F.K+4*B₁+4) := by
  unfold eCost
  rw [ht.small]
  exact sensitivity_cap hr.round.pins hr.endScale hr.round.short F.s F.K B₁ F.τ j o

theorem e_jump (i : I) :
    FromRest (fun x => F.nextPremium x i) (F.eCost i) := by
  intro j x o
  have he := premium_oscillates hr.round.pins F.s (F.p^4) hr.endScale.nn
    (show 0 ≤ priceScale F.N F.K by unfold priceScale; positivity)
    hr.endScale.slope_small F.τ i j x o none
  have hz : F.eCost i j none = 0 := by
    simp [eCost,Lists.sensitivity,freshCharge,endPay,Lists.bill,no_offer]
  exact he.trans_eq (congrArg (_ + ·) hz |>.trans (add_zero _))

theorem boost_jump (q : Item Ω) :
    FromRest (F.boost (.inr q)) (F.eCost q.1) := by
  intro j x o
  change |F.nextPremium _ q.1 / F.Γ q.1 - F.nextPremium _ q.1 / F.Γ q.1| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le (hr.base q.1))]
  exact (div_le_self (abs_nonneg _) (hr.base _)).trans (hr.e_jump _ j x o)

theorem global_jump (b : Bool) (q : Item Ω) :
    FromRest (F.col b (.inr q)) (fun j o => 6 * F.globalCost q j o) := by
  intro j x o
  let y := Function.update x j o
  let z := Function.update x j none
  let c : Item Ω ⊕ Item Ω := .inr q
  have h₁ : |F.row true q y - F.row true q z| ≤ 3 * F.zCost q j o :=
    (mixed_jump hr.round.geo.order (q := q) Subset.rfl (hr.round.toPrepared.full_floor q)
      hr.round.pins hr.round.charge.pos j x o).trans
      (mul_le_mul_of_nonneg_left (movement_range hr.round.pins hr.round.charge.pos F.S q j o).2
        (by norm_num))
  have h₂ : |F.boost c y - F.boost c z| ≤ F.eCost q.1 j o := hr.boost_jump q j x o
  have he := hr.increase c
  change |F.row true q y * F.boost c y - F.row true q z * F.boost c z| ≤ 6 * F.globalCost q j o
  rw [show F.row true q y * F.boost c y - F.row true q z * F.boost c z =
    (F.row true q y - F.row true q z)*F.boost c y +
      F.row true q z*(F.boost c y - F.boost c z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (zero_le_one.trans (he.low y)),
    abs_of_nonneg (hr.row_bounds true q z).1,globalCost]
  refine (add_le_add (mul_le_mul h₁ (he.high y) (zero_le_one.trans (he.low y))
    ((abs_nonneg _).trans h₁)) (mul_le_mul (hr.row_bounds true q z).2 h₂ (abs_nonneg _)
      (by norm_num))).trans ?_
  linarith only [hr.e_nn q.1 j o]

end Ready
end RoundData

end LinearCycles.ListChoice
end
