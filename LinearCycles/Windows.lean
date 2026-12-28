module

public import LinearCycles.Tilt

/-! Omitting tested slots and bounding the total change due to hits. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))
  (H H' : ∀ i, Ω i → Prop)

omit [Fintype ι] [DecidableEq ι] in
theorem q_mono (hs : ∀ i a, H' i a → H i a) (i : ι) : q P H' i ≤ q P H i := by
  apply Law.mono
  intro a
  by_cases h : H' i a
  · simp [h,hs i a h]
  by_cases e : H i a <;> simp [h,e]

omit [Fintype ι] [DecidableEq ι] in
theorem window_factor (hs : ∀ i a, H' i a → H i a) (hq : ∀ i, q P H i ≤ 1/2)
    (i : ι) (a : Ω i) :
    factor P H i a ≤ Real.exp (2 * (q P H i - q P H' i)) * factor P H' i a := by
  by_cases he : H i a
  · rw [factor,ite_eq_left he]
    exact mul_nonneg (Real.exp_pos _).le (factor_nonneg _ _ _ _)
  have he' := mt (hs i a) he
  simp only [factor,ite_eq_right he,ite_eq_right he']
  have hh := hq i
  have hd := q_mono P H H' hs i
  have h1 : 0 < 1 - q P H i := by linarith
  have h2 : 0 < 1 - q P H' i := by linarith
  rw [← div_eq_mul_inv,le_div_iff₀ h2,inv_mul_eq_div,div_le_iff₀ h1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) h1.le)
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hh)]

omit [Fintype ι] in
theorem window_weight (hs : ∀ i a, H' i a → H i a) (hq : ∀ i, q P H i ≤ 1/2)
    {w : ℝ} (hw : 0 ≤ w) (S : Finset ι) (x : ∀ i, Ω i) :
    weight P H w S x ≤ Real.exp (2 * ∑ i ∈ S, (q P H i - q P H' i)) *
      weight P H' w S x := by
  induction S using Finset.induction_on with
  | empty => simp [weight]
  | @insert i S hi ih =>
    have hm := mul_le_mul ih (window_factor P H H' hs hq i (x i))
      (factor_nonneg P H i _) (mul_nonneg (Real.exp_pos _).le (weight_nonneg P H' w S x hw))
    rw [sum_insert hi,mul_add,Real.exp_add]
    unfold weight at *
    rw [prod_insert hi,prod_insert hi]
    convert hm using 1 <;> ring

theorem window_test (hs : ∀ i a, H' i a → H i a) (hq : ∀ i, q P H i ≤ 1/2)
    {w : ℝ} (hw : 0 ≤ w) {f : (∀ i, Ω i) → ℝ} (hf : ∀ z, 0 ≤ f z)
    (S : Finset ι) (x : ∀ i, Ω i) :
    test P H w f S x ≤ Real.exp (2 * ∑ i, (q P H i - q P H' i)) * test P H' w f S x := by
  unfold test
  rw [← scale]
  apply mono
  intro z
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (window_weight _ _ _ hs hq hw _ _) (hf _)

omit [Fintype ι] [DecidableEq ι] in
theorem factor_abs_bound (j : ι) (hq : q P H j ≤ 1/2) (a : Ω j) :
    |factor P H j a - 1| ≤ (if H j a then 1 else 0) + 2 * q P H j := by
  have h0 := q_nonneg P H j
  by_cases e : H j a
  · simp [factor,e]; linarith
  have h1 : 0 < 1 - q P H j := by linarith
  have hh := (one_le_inv₀ h1).mpr (sub_le_self _ h0)
  simp only [factor,ite_eq_right e,zero_add,abs_of_nonneg (sub_nonneg.mpr hh)]
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ h1]
  nlinarith

end LinearCycles.Law
end
