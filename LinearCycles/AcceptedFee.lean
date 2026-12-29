module

public import LinearCycles.AfterAcceptance

/-! Charge the increase of the quadratic cost to the first fee. This uses only nonnegativity of the mass remaining in the family. -/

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
namespace Ready
variable (hr : F.Ready)
include hr

theorem accepted_split (hi : i ∉ C) (x : Proposals Ω) (f : ∀ i, Ω i) :
    rawAmount (hr.after x C f) i +
      (∑ q, if F.touched x C q then family F.s.item i q * F.row true q x else 0) =
    F.mass i true x := by
  have he : (∑ q, family (F.surviving x C) i q) = rawAmount (hr.after x C f) i :=
    family_sum _ _
  rw [← he,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : q.1 = i
  · by_cases ht : F.touched x C q <;>
      simp [family,surviving,hq,hi,ht,RoundData.preliminary]
  simp [family,hq]

theorem quadratic_paid (hx : Drawn F.trial F.T F.N F.τ x H f)
    (hs : F.D.SmallCharges F.s F.T F.N F.p x)
    (hi : i ∈ (hr.after x (served x H) f).waiting) :
    (rawAmount (hr.after x (served x H) f) i-1)^2 / 2 ≤
      (F.mass i true x - 1)^2 / 2 + 3 * allowance F.N * F.D.mixing F.T F.N i x := by
  obtain ⟨hw,hc⟩ := mem_sdiff.mp hi
  have hh := hr.accepted_split hc x f
  have hu := hr.erased_mass hx hs hw
  let a := rawAmount (hr.after x (served x H) f) i
  let b := F.mass i true x
  have ha : 0 ≤ a := sum_nonneg fun _ _ => (hr.after _ _ _).nonneg _ _
  have he : a ≤ b := by
    refine le_trans ?_ hh.le
    refine le_add_of_nonneg_right (sum_nonneg fun q _ => ?_)
    split <;> [exact mul_nonneg (hr.family_nn _ _) (hr.row_bounds _ _ _).1; exact le_rfl]
  have hd : b - a ≤ 3 * allowance F.N * F.D.mixing F.T F.N i x := by
    unfold a b
    linarith only [hh,hu]
  change (a-1)^2/2 ≤ (b-1)^2/2 + _
  linarith only [hd,pow_le_pow_left₀ ha he 2]

end Ready
end RoundData

end LinearCycles.ListChoice
end
