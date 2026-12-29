module

public import LinearCycles.WeakDifference

/-! The mass of a waiting family stays in the interval for the quadratic Lipschitz estimate. Its mean differs from the original mass by at most twice the multiplier error. -/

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

theorem square_shift {m n : ℝ} (hm : 0 ≤ m ∧ m ≤ 4) (hn : 0 ≤ n ∧ n ≤ 4) :
    |(m-1)^2/2 - (n-1)^2/2| ≤ 3*|m-n| := by
  rw [show (m-1)^2/2 - (n-1)^2/2 = (m+n-2)/2*(m-n) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith only [hm,hn])) (abs_nonneg _)

namespace Ready
variable (hr : F.Ready)
include hr

theorem mass_range (hi : i ∈ F.s.waiting) (b : Bool) (x : Proposals Ω) :
    0 ≤ F.mass i b x ∧ F.mass i b x ≤ 4 := by
  refine ⟨sum_nonneg (fun q _ => mul_nonneg (hr.family_nn i q) (hr.row_bounds b q x).1),?_⟩
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (hr.row_bounds b q x).2 (hr.family_nn i q)).trans ?_
  rw [← Finset.sum_mul,total_family]
  linarith only [(hr.amount hi).2]

theorem near_mass (hi : i ∈ F.s.waiting) :
    |F.P.mean (F.mass i true) - rawAmount F.s i| ≤ 2*F.slackCost := by
  have hl : rawAmount F.s i ≤ F.P.mean (F.mass i true) := by
    rw [← total_family]
    unfold RoundData.mass
    simp only [Law.sum,Law.scale]
    exact sum_le_sum fun q _ => le_mul_of_one_le_right (hr.family_nn i q)
      (hr.change_mean (F.S.sub_full _ q)).1
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  unfold RoundData.mass
  simp only [Law.sum,Law.scale]
  rw [sub_le_iff_le_add]
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (hr.change_mean (F.S.sub_full _ q)).2 (hr.family_nn i q)).trans ?_
  rw [← Finset.sum_mul,total_family]
  linarith only [mul_le_mul_of_nonneg_right (hr.amount hi).2 F.slackCost_nn,F.slackCost_nn]

theorem mean_shift (hi : i ∈ F.s.waiting) :
    (F.P.mean (F.mass i true) - 1)^2 / 2 ≤ (rawAmount F.s i - 1)^2 / 2 + 6 * F.slackCost := by
  have hm : 0 ≤ F.P.mean (F.mass i true) ∧ F.P.mean (F.mass i true) ≤ 4 :=
    ⟨F.P.ge_zero (fun x => (hr.mass_range hi true x).1),
     (F.P.mono (fun x => (hr.mass_range hi true x).2)).trans_eq (F.P.mean_const _)⟩
  have hn : 0 ≤ rawAmount F.s i ∧ rawAmount F.s i ≤ 4 := by
    constructor <;> linarith only [hr.amount hi]
  linarith only [(abs_le.mp (square_shift hm hn)).2,hr.near_mass hi]

theorem quadratic_diff (hi : i ∈ F.s.waiting) (x : Proposals Ω) :
    |(F.mass i true x-1)^2/2 - (F.mass i false x-1)^2/2| ≤ 9 * F.maximum i x := by
  have he := square_shift (hr.mass_range hi true x) (hr.mass_range hi false x)
  linarith only [he,hr.mass_diff i x]

end Ready
end RoundData

end LinearCycles.ListChoice
end
