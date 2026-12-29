module

public import LinearCycles.EndChange

/-! The cost for a single proposal controls changes at arbitrary values of the other coordinates, even across the clipping threshold. -/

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
include ht

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem moved_premium (s : State I V Ω) (δ : ℝ) (hy : 0 ≤ y) (hm : 0 ≤ M)
    (hs : y*allowance N ≤ 1/2) (τ : I → ℝ) (j l : I) (x z : ∀ i, Option (Ω i))
    (hz : ∀ i, i ≠ l → x i = z i) :
    D.premium T δ y M (D.update s T δ τ N x) j -
      D.premium T δ y M (D.update s T δ τ N z) j ≤ D.sensitivity s T δ y M τ j l (x l) := by
  by_cases hv : 1 ≤ D.future T δ y (D.update s T δ τ N z) j
  · refine le_trans (b := 0) ?_ (sensitivity_nn ht s δ hy hm τ j l _)
    refine sub_nonpos.mpr ((ht.premium_range δ y hm _ j).2.trans ?_)
    rw [premium,chance,min_eq_left hv,mul_one]
  have hu : D.future T δ y τ j < 1 := by
    refine lt_of_le_of_lt ?_ (lt_of_not_ge hv)
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (ht.rate_nn _ _ _)
    exact mul_le_mul_of_nonneg_left (sub_le_sub
      (le_add_of_nonneg_right (increment_range ht s τ δ z i).1) le_rfl) hy
  unfold premium chance
  rw [min_eq_right (le_of_not_ge hv),add_sub_add_left_eq_sub,← mul_sub]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub (min_le_right _ _) le_rfl) hm).trans ?_
  rw [future,future,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [factor,ite_eq_left hu]
  have hmove := moved_account ht s δ τ i l x z hz
  have hh := exp_movement
    ((mul_le_mul_of_nonneg_left (increment_range ht s τ δ x i).2.1 hy).trans hs)
    (mul_nonneg hy (fresh_nonneg ht s δ τ i l (x l)).1)
    (by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hmove hy :
      y*D.increment s T δ τ N x i - y*D.increment s T δ τ N z i ≤
        y * D.freshCharge s T δ τ i l (x l))
  have he := mul_le_mul_of_nonneg_left hh
    (mul_nonneg hm (mul_nonneg (ht.rate_nn δ j i) (exp_pos (y*(τ i-1/200))).le))
  have eq (u : ∀ i, Option (Ω i)) :
      y * (D.update s T δ τ N u i - 1/200) =
        y * (τ i - 1/200) + y * D.increment s T δ τ N u i := by unfold update; ring
  rw [eq x,eq z,exp_add,exp_add]
  linarith only [he]

omit [∀ i, Fintype (Ω i)] in
theorem premium_oscillates (s : State I V Ω) (δ : ℝ) (hy : 0 ≤ y) (hm : 0 ≤ M)
    (hs : y*allowance N ≤ 1/2) (τ : I → ℝ) (j : I) :
    Law.Oscillates (fun x => D.premium T δ y M (D.update s T δ τ N x) j)
      (D.sensitivity s T δ y M τ j) := by
  intro l x a b
  have hh (a b : Option (Ω l)) := moved_premium ht s δ hy hm hs τ j l
    (Function.update x l a) (Function.update x l b) (fun i hi => by simp [hi])
  simp only [Function.update_self] at hh
  exact abs_sub_le_iff.mpr ⟨(hh a b).trans (le_add_of_nonneg_right
    (sensitivity_nn ht s δ hy hm τ j l b)),(hh b a).trans (le_add_of_nonneg_left
    (sensitivity_nn ht s δ hy hm τ j l a))⟩

end Lists

end LinearCycles.ListChoice
end
