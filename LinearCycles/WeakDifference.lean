module

public import LinearCycles.WeakMass
public import LinearCycles.HardMass

/-! The interpolated and hard multipliers agree unless there is a weak hit and the interpolation has not reached one. Sum their differences with the old weights. -/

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

namespace Ready
variable (hr : F.Ready)
include hr

theorem sensitive_mass (i : I) (x : Proposals Ω) :
    (∑ q, if F.sensitive q x then family F.s.item i q else 0) ≤ F.maximum i x := by
  by_cases hu : F.D.exposure F.T i x < 2 * allowance F.N
  · rw [maximum,min_eq_left hu.le]
    refine le_trans (sum_le_sum fun q _ => ?_) (hr.weak_mass i x)
    split
    next h => rw [ite_eq_left h.1]
    split <;> [exact hr.family_nn i q;exact le_rfl]
  refine le_trans (le_of_eq (sum_eq_zero fun q _ => ?_)) (hr.maximum_nn i x)
  split
  next h =>
    unfold family
    exact ite_eq_right fun he : q.1 = i => hu (he ▸ h.2)
  rfl

theorem same_rate (hR : F.S.Subrule F.D q R) (hs : ¬ F.sensitive q x) :
    F.change true q R x = F.change false q R x := by
  simp only [change,↓reduceIte,Bool.false_eq_true,Scheme.factorAt,Retained.factor,
    Retained.relative,Retained.mixed,Retained.hardRate]
  by_cases hh : 2 * allowance F.N ≤ F.D.exposure F.T q.1 x
  · rw [all_mix hr.round.charge.pos hh]
    ring
  have hw : ¬ F.weak q x := fun h => hs ⟨h,lt_of_not_ge hh⟩
  have he : R.hit F.D q x ↔ R.hard F.D q x := by
    refine ⟨?_,Retained.hard_hit⟩
    rintro ⟨v,hv,hz⟩
    rcases strong_or_weak hz with hd | ⟨i,hi,he⟩
    · exact ⟨v,hv,hz,hd⟩
    exact (hw ⟨i,v,hR.1 hv,hi,he⟩).elim
  have ht : R.numerator F.D q (F.S.corrections F.D F.B F.s.item F.P x) x =
      R.hardValue F.D q (F.S.corrections F.D F.B F.s.item F.P x) x := by
    simp only [Retained.numerator,Retained.hardValue,he]
  rw [ht]
  ring

theorem difference_rate (hR : F.S.Subrule F.D q R) (x : Proposals Ω) :
    |F.change true q R x - F.change false q R x| ≤ if F.sensitive q x then (3:ℝ) else 0 := by
  split
  · rw [abs_le]
    constructor <;> linarith only [hr.change_range hR true x,hr.change_range hR false x]
  next h => rw [hr.same_rate hR h,sub_self,abs_zero]

theorem mass_diff (i : I) (x : Proposals Ω) :
    |F.mass i true x - F.mass i false x| ≤ 3 * F.maximum i x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr.sensitive_mass i x) (by norm_num))
  rw [mass,mass,← sum_sub_distrib,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hr.family_nn i q)]
  refine (mul_le_mul_of_nonneg_left (hr.difference_rate (F.S.sub_full _ q) x)
    (hr.family_nn i q)).trans_eq ?_
  split <;> ring

theorem mass_diff_second (i : I) :
    F.P.mean (fun x => (F.mass i true x - F.mass i false x)^2) ≤
      18 * allowance F.N * (F.p * endCount F.N) := by
  have hn : 0 ≤ allowance F.N := by unfold allowance; positivity
  refine le_trans (b := F.P.mean (fun x => 18 * allowance F.N * F.maximum i x)) (F.P.mono fun x => ?_) ?_
  · rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hr.mass_diff i x) 2).trans ?_
    have hm : F.maximum i x ≤ 2 * allowance F.N := min_le_right _ _
    linarith only [mul_le_mul_of_nonneg_right hm (hr.maximum_nn i x)]
  rw [F.P.scale (18 * allowance F.N)]
  exact mul_le_mul_of_nonneg_left (hr.maximum_mean i) (by positivity)

end Ready
end RoundData

end LinearCycles.ListChoice
end
