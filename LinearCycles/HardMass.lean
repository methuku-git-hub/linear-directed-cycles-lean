module

public import LinearCycles.MassVariance
public import LinearCycles.ContactMass

/-! Variance of one family's preliminary mass when weak hits are ignored. Control one-coordinate changes by the weight near a strong site. -/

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

def mass (F : RoundData I V Ω) (i : I) (b : Bool) (x : Proposals Ω) :=
  ∑ q, family F.s.item i q * F.row b q x

def closeWeight (F : RoundData I V Ω) (i j : I) (o : Option (Ω j)) :=
  ∑ q, family F.s.item i q * Law.flag (F.S.closeOffer F.D q j) o

theorem mass_eq (F : RoundData I V Ω) (i : I) (b : Bool) (x : Proposals Ω) :
    (F.moved i b x).mass = F.mass i b x := rfl

omit [Fintype V] in
theorem total_family (F : RoundData I V Ω) (i : I) :
    (∑ q, family F.s.item i q) = rawAmount F.s i := family_sum _ _

namespace Ready
variable (hr : F.Ready)
include hr

theorem family_nn (i : I) (q : Item Ω) : 0 ≤ family F.s.item i q :=
  Limits.family_nn hr.round.weight i q

theorem amount (hi : i ∈ F.s.waiting) : 8/10 ≤ rawAmount F.s i ∧ rawAmount F.s i ≤ 12/10 :=
  hr.within.range hr.fixed hi

theorem close_mean_sum (hi : i ∈ F.s.waiting) :
    (∑ j, (F.trial.law j).mean (F.closeWeight i j)) ≤ 2*(F.reach*F.p) := by
  unfold closeWeight
  simp only [Law.sum,Law.scale]
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hr.close_mean q)
    (hr.family_nn i q)).trans ?_
  rw [← Finset.sum_mul,total_family]
  exact mul_le_mul_of_nonneg_right (by linarith only [(hr.amount hi).2])
    (mul_nonneg F.reach_nn F.trial.pos.le)

theorem hard_motion (i : I) :
    FromRest (F.mass i false) (fun l a => 3 * F.closeWeight i l a) := by
  intro l y a
  simp only [mass,closeWeight,← sum_sub_distrib,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  have he := hard_jump hr.round.geo.order (S := F.S) (q := q) (R := F.S.full F.D q)
    Subset.rfl (hr.round.toPrepared.full_floor q) l y a
  rw [← mul_sub,abs_mul,abs_of_nonneg (hr.family_nn i q),mul_left_comm 3]
  exact mul_le_mul_of_nonneg_left he (hr.family_nn i q)

theorem hard_variance (hi : i ∈ F.s.waiting) (hs : StrongCap F.D F.s w) (hw : 0 ≤ w) :
    F.P.mean (fun x => (F.mass i false x - F.P.mean (F.mass i false))^2) ≤
      36*F.reach^2*w*F.p := by
  have hu := independent_variance F.trial.law (hr.hard_motion i).oscillates
    (fun l a => mul_le_mul_of_nonneg_left (hr.close_family hs hw i l a) (by norm_num))
  simp only [Law.scale,← Finset.mul_sum] at hu
  refine hu.trans ?_
  have hb := F.reach_nn
  linarith only [mul_le_mul_of_nonneg_left (hr.close_mean_sum hi)
    (show 0 ≤ F.reach*w by positivity)]

end Ready
end RoundData

end LinearCycles.ListChoice
end
