module

public import LinearCycles.ReferencePrefix

/-! For each future divide the mass of failing pasts by the product of the two separate masses. This gives a lower bound on the conditional failure probability and handles zero-mass futures automatically. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {a : ℕ} {F : List A → ℝ}

def pastTest (a : ℕ) (F : List A → ℝ) (y : List A) :=
  avg D.law a (fun x => strict D.test (x++y) * F (x++y))

def prediction (a : ℕ) (F : List A → ℝ) (y : List A) :=
  D.pastTest a F y / (D.sigma a * weight D.test y)

omit [Fintype V] in
theorem past_nonneg (a : ℕ) (hF : ∀ x, 0 ≤ F x) (y : List A) : 0 ≤ D.pastTest a F y :=
  avg_nonneg D.law fun _ _ => mul_nonneg (strict_mem D.test_unit _).1 (hF _)

omit [Fintype V] in
theorem past_bound (ha : 0 < a) (hF : ∀ x, F x ≤ 1) {y : List A} (hy : 0 < y.length) :
    D.pastTest a F y ≤ D.sigma a * weight D.test y := by
  unfold pastTest sigma total
  rw [← avg_scale_right]
  apply avg_mono
  intro x hx
  have hh := strict_upper D.test_unit (ha.trans_eq hx.symm) (by simp [hy] :
    x.length < (x++y).length)
  simp only [part,List.take_left,List.drop_zero,List.take_length,List.drop_left] at hh
  exact (mul_le_of_le_one_right (strict_mem D.test_unit _).1 (hF _)).trans hh

omit [Fintype V] in
theorem prediction_nonneg (a : ℕ) (hF : ∀ x, 0 ≤ F x) (y : List A) :
    0 ≤ D.prediction a F y :=
  div_nonneg (D.past_nonneg a hF y)
    (mul_nonneg (total_nonneg _ D.test_unit _) (weight_mem D.test_unit _).1)

omit [Fintype V] in
theorem prediction_le (ha : 0 < a) (hF : ∀ x, F x ≤ 1) {y : List A} (hy : 0 < y.length) :
    D.prediction a F y ≤ 1 := by
  let b := D.sigma a * weight D.test y
  have hb : 0 ≤ b := mul_nonneg (total_nonneg _ D.test_unit _) (weight_mem D.test_unit _).1
  change D.pastTest a F y / b ≤ 1
  rcases hb.eq_or_lt with hh|hh
  · simp [← hh]
  exact (div_le_one hh).mpr (D.past_bound ha hF hy)

omit [Fintype V] in
theorem prediction_cost (ha : 0 < a) (hF : ∀ x, 0 ≤ F x) {y : List A} (hy : 0 < y.length) :
    avg D.law a (fun x => strict D.test (x++y) * D.prediction a F y) ≤ D.pastTest a F y := by
  have hh := D.past_bound ha (fun _ => le_rfl : ∀ _ : List A, (1:ℝ) ≤ 1) hy
  simp only [pastTest,mul_one] at hh
  rw [avg_scale_right]
  refine le_trans (mul_le_mul_of_nonneg_right hh (D.prediction_nonneg a hF y)) ?_
  unfold prediction
  by_cases h : D.sigma a * weight D.test y = 0
  · rw [h,zero_mul]
    exact D.past_nonneg a hF y
  exact (mul_div_cancel₀ _ h).le

end LinearCycles.Intervals.Model
end
