module

public import LinearCycles.RoundBudget

/-! Only accepted weak hits require a separate deletion fee. Their original mass is bounded by the weak charge of the accepted proposals. -/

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
variable {cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {H : Finset (I × I)} {C : Finset I} {f : ∀ i, Ω i} {s' : State I V Ω}
  {B' : Board V} {M c₀ : ℝ} {Z : V × V → ℕ → ℝ}

def touched (F : RoundData I V Ω) (x : Proposals Ω) (C : Finset I) (q : Item Ω) :=
  ∃ j ∈ C, weakOffer F.D q j (x j)

def preliminary (F : RoundData I V Ω) (x : Proposals Ω) (q : Item Ω) :=
  F.s.item q * F.row true q x

namespace Ready
variable (hr : F.Ready)
include hr

theorem accepted_mass (hx : Drawn F.trial F.T F.N F.τ x H f)
    (hs : F.D.SmallCharges F.s F.T F.N F.p x) (hi : i ∈ F.s.waiting) :
    (∑ q, if F.touched x (served x H) q then family F.s.item i q else 0) ≤ allowance F.N := by
  refine le_trans ?_ (hx.kept.budget hr.round.pins hr.round.charge hr.round.short i (hs.light i hi))
  refine le_trans (b := ∑ j ∈ served x H, ∑ q,
    if weakOffer F.D q j (x j) then family F.s.item i q else 0) ?_ (sum_le_sum fun j _ => ?_)
  · rw [sum_comm]
    refine sum_le_sum fun q _ => ?_
    have hn (j) : 0 ≤ if weakOffer F.D q j (x j) then family F.s.item i q else 0 := by
      split <;> [exact hr.family_nn _ _;exact le_rfl]
    split
    next h =>
      obtain ⟨j,hj,he⟩ := h
      exact le_trans (by simp [he]) (single_le_sum (fun j _ => hn j) hj)
    exact sum_nonneg fun j _ => hn j
  rw [charge_split]
  exact (hr.weak_cost i j (x j)).trans (le_add_of_nonneg_left (hr.round.pins.bill_nn _ _ _ _))

theorem touched_rate (ht : F.touched x C q) :
    F.row true q x ≤ 3 * F.D.mixing F.T F.N q.1 x := by
  obtain ⟨j,_,v,hv,hj,hh⟩ := ht
  have he : (F.S.full F.D q).hit F.D q x := ⟨v,hv,hv,j,hj,.inr hh.1⟩
  have hu := Retained.rates (hr.round.toPrepared.full_floor q) x
  have hb : (F.S.full F.D q).baseRate F.D q F.P
      (F.S.corrections F.D F.B F.s.item F.P) x = 0 := by
    rw [Retained.baseRate,Retained.numerator,Capped.raw,ite_eq_left he,zero_div]
  simp only [row,change,↓reduceIte,Scheme.factorAt,Retained.factor,Retained.interpolation,hb,
    sub_zero,zero_add]
  rw [mul_comm 3]
  exact mul_le_mul_of_nonneg_left hu.2.2 (F.D.mix_range _ _ _ _).1

theorem erased_mass (hx : Drawn F.trial F.T F.N F.τ x H f)
    (hs : F.D.SmallCharges F.s F.T F.N F.p x) (hi : i ∈ F.s.waiting) :
    (∑ q, if F.touched x (served x H) q then family F.s.item i q * F.row true q x else 0) ≤
      3 * allowance F.N * F.D.mixing F.T F.N i x := by
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr.accepted_mass hx hs hi)
    (mul_nonneg (by norm_num) (F.D.mix_range _ _ _ _).1))
  rw [Finset.mul_sum]
  refine sum_le_sum fun q _ => ?_
  split
  next ht =>
    by_cases hq : q.1 = i
    · rw [mul_comm (family _ _ _),← hq]
      exact mul_le_mul_of_nonneg_right (hr.touched_rate ht) (hr.family_nn _ _)
    simp [family,hq]
  simp

end Ready
end RoundData

end LinearCycles.ListChoice
end
