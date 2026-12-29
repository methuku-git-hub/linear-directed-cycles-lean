module

public import LinearCycles.NumeratorLocality

/-! The interpolation coefficient has a charge bound on its movement. The ordinary and strong multipliers share the original normalizing expectation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i l : I} {T : I → V → ℝ} {N : ℕ} {x : Proposals Ω}

omit [∀ i, Fintype (Ω i)] in
theorem exposure_change (D : Lists I V Ω) (T : I → V → ℝ) (i l : I)
    (x : Proposals Ω) (o : Option (Ω l)) :
    D.exposure T i (Function.update x l o) - D.exposure T i (Function.update x l none) =
      D.weakPay T i l o := by
  rw [exposure,exposure,← sum_sub_distrib,sum_eq_single_of_mem l (mem_univ l)]
  · simp [weakPay,bill,no_offer]
  exact fun j _ hj => by rw [Function.update_of_ne hj,Function.update_of_ne hj,sub_self]

omit [∀ i, Fintype (Ω i)] in
theorem mixing_change [Fintype V] (ht : D.Pins T N) (hn : 0 < (N:ℝ)) (i l : I)
    (x : Proposals Ω) (o : Option (Ω l)) :
    |D.mixing T N i (Function.update x l o) - D.mixing T N i (Function.update x l none)| ≤
      D.weakPay T i l o / allowance N := by
  unfold mixing
  refine (clip_lipschitz _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_right,← sub_div,exposure_change,abs_of_nonneg]
  exact div_nonneg (ht.bill_nn _ _ _ _) (by unfold allowance; positivity)

end Lists
namespace Retained
open Lists
variable {D : Lists I V Ω} {x : Proposals Ω} {P : Law (Proposals Ω)}
    {q : Item Ω} {v : V} {R U : Retained V} {r : Key V → ℝ}
    {b b' : Key V → V → ℝ} {F : Proposals Ω → Key V → ℝ}

def baseRate (R : Retained V) (D : Lists I V Ω) (q : Item Ω) (P : Law (Proposals Ω))
    (F : Proposals Ω → Key V → ℝ) (x : Proposals Ω) :=
  R.numerator D q (F x) x / R.normalizer D q P F

def hardRate (R : Retained V) (D : Lists I V Ω) (q : Item Ω) (P : Law (Proposals Ω))
    (F : Proposals Ω → Key V → ℝ) (x : Proposals Ω) :=
  R.hardValue D q (F x) x / R.normalizer D q P F

theorem interpolation (R : Retained V) (D : Lists I V Ω) (q : Item Ω)
    (P : Law (Proposals Ω)) (F : Proposals Ω → Key V → ℝ) (x : Proposals Ω) (u : ℝ) :
    R.relative D q P F x u = R.baseRate D q P F x +
      u * (R.hardRate D q P F x - R.baseRate D q P F x) := by
  unfold relative baseRate hardRate mixed
  ring

theorem rates (hm : 2/3 ≤ R.normalizer D q P F) (x : Proposals Ω) :
    0 ≤ R.baseRate D q P F x ∧ R.baseRate D q P F x ≤ R.hardRate D q P F x ∧
      R.hardRate D q P F x ≤ 3 := by
  have hh : 0 < R.normalizer D q P F := by linarith only [hm]
  refine ⟨div_nonneg (Capped.raw_bounds _ _ _).1 hh.le,
    div_le_div_of_nonneg_right (hard_dominates _ _ _ _ _) hh.le,(div_le_iff₀ hh).mpr ?_⟩
  unfold hardValue
  linarith only [hm,(Capped.raw_bounds R.keys (F x) (R.hard D q x)).2]

theorem base_mean (hm : 0 < R.normalizer D q P F) :
    P.mean (R.baseRate D q P F) = 1 := by
  unfold baseRate
  simp only [div_eq_mul_inv,Law.scale_right]
  exact mul_inv_cancel₀ hm.ne'

end Retained

end LinearCycles.ListChoice
end
