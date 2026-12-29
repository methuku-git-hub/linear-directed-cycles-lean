module

public import LinearCycles.EndForbidden

/-! Linear control of a capped sum of exponentials. The coefficient is zero once the old sum has reached the cap. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v : V} {N : ℕ}
variable {s t : State I V Ω}
variable {p : ℝ}
variable [Fintype V] {T : I → V → ℝ} {l : I} {a : Option (Ω l)} {δ : ℝ}
variable {η : ℝ} {F : ∀ i, Option (Ω i) → Prop}
    {x : ∀ i, Option (Ω i)} {C : Finset I}
variable {τ : I → ℝ} {f : ∀ i, Ω i} (ht : D.Pins T N)
variable {y M : ℝ}

theorem exp_small {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    exp a ≤ 1 + 2*a := by
  have hh : a < 1 := by linarith
  refine (exp_bound_div_one_sub_of_interval ha hh).trans
    ((div_le_iff₀ (sub_pos.mpr hh)).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left hb ha]

def factor (D : Lists I V Ω) (T : I → V → ℝ) (δ y M : ℝ) (τ : I → ℝ) (l i : I) :=
  if D.future T δ y τ l < 1 then
    2*y*M*(D.rate T δ l i * exp (y*(τ i-1/200))) else 0

namespace Pins
include ht
omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem factor_nn (hy : 0 ≤ y) (hm : 0 ≤ M) (δ : ℝ) (τ : I → ℝ) (l i : I) :
    0 ≤ D.factor T δ y M τ l i := by
  have := ht.rate_nn δ l i
  unfold factor
  split <;> positivity

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem factor_total (hy : 0 ≤ y) (hm : 0 ≤ M) (δ : ℝ) (τ : I → ℝ) (l : I) :
    ∑ i, D.factor T δ y M τ l i ≤ 2*y*(D.premium T δ y M τ l - 1) := by
  by_cases hu : D.future T δ y τ l < 1
  · simp only [factor,hu,↓reduceIte,← Finset.mul_sum,premium,chance,min_eq_right hu.le]
    unfold future
    exact le_of_eq (by ring)
  simp only [factor,hu,↓reduceIte,sum_const_zero]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (ht.premium_range δ y hm τ l).1)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem premium_mono (hy : 0 ≤ y) (hm : 0 ≤ M) (δ : ℝ) (l : I) {σ : I → ℝ}
    (he : ∀ i, τ i ≤ σ i) :
    D.premium T δ y M τ l ≤ D.premium T δ y M σ l := by
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) hm)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (ht.rate_nn _ _ _)
  exact mul_le_mul_of_nonneg_left (sub_le_sub (he i) le_rfl) hy

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem premium_delta (hy : 0 ≤ y) (hm : 0 ≤ M) (δ : ℝ) (l : I) (τ u : I → ℝ)
    (hn : ∀ i, 0 ≤ u i) (hs : ∀ i, y*u i ≤ 1/2) :
    D.premium T δ y M (fun i => τ i + u i) l - D.premium T δ y M τ l ≤
      ∑ i, D.factor T δ y M τ l i * u i := by
  by_cases hh : D.future T δ y τ l < 1
  · unfold premium chance
    rw [min_eq_right hh.le,add_sub_add_left_eq_sub,← mul_sub]
    refine (mul_le_mul_of_nonneg_left (sub_le_sub (min_le_right _ _) le_rfl) hm).trans ?_
    rw [future,future,← sum_sub_distrib,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [factor,ite_eq_left hh]
    have he := mul_le_mul_of_nonneg_left (exp_small (mul_nonneg hy (hn i)) (hs i))
      (mul_nonneg hm (mul_nonneg (ht.rate_nn δ l i) (exp_pos (y*(τ i-1/200))).le))
    rw [show y * (τ i + u i - 1/200) = y*(τ i-1/200) + y*u i by ring,exp_add]
    linarith only [he]
  refine le_trans (b := 0) ?_ (sum_nonneg fun i _ => mul_nonneg (ht.factor_nn hy hm δ τ l i) (hn i))
  refine sub_nonpos.mpr ((ht.premium_range δ y hm _ l).2.trans ?_)
  rw [premium,chance,min_eq_left (le_of_not_gt hh),mul_one]

end Pins
end Lists

end LinearCycles.ListChoice
end
