module

public import LinearCycles.DiscountMean

/-! An upper tangent with quadratic remainder for the squared positive part, and finite mean bounds that allow the weight and the error to be dependent. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

namespace Charges
variable {X : Type} [Fintype X] {P : Law X} {u v s : ℝ} {f g h : X → ℝ}

theorem positive_square (s x : ℝ) :
    (max (s+x) 0)^2 ≤ (max s 0)^2 + (2*max s 0*x + x^2) := by
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs]
    rcases le_total 0 (s+x) with hh | hh
    · rw [max_eq_left hh]
      exact le_of_eq (by ring)
    rw [max_eq_right hh]
    linarith only [sq_nonneg (s+x)]
  rw [max_eq_right hs]
  rcases le_total 0 (s+x) with hh | hh
  · rw [max_eq_left hh]
    have hx : s+x ≤ x := by linarith only [hs]
    linarith only [pow_le_pow_left₀ hh hx 2]
  rw [max_eq_right hh]
  linarith only [sq_nonneg x]

theorem mixed_mean (hu : 0 < u) (hg : P.mean g ≤ v)
    (hf : P.mean (fun x => (f x - 1)^2) * u⁻¹ ≤ v)
    (hh : u * P.mean (fun x => (g x)^2) ≤ v) :
    P.mean (fun x => f x * g x) ≤ 2 * v := by
  refine le_trans (b := P.mean (fun x => g x +
    (1/2)*((f x - 1)^2*u⁻¹ + u*(g x)^2))) (P.mono fun x => ?_) ?_
  · rw [← div_eq_mul_inv]
    field_simp
    linarith only [sq_nonneg ((f x - 1) - u*g x)]
  simp only [Law.plus,Law.scale,Law.scale_right]
  linarith only [hh,hf,hg]

theorem excess_mean (hs : 0 ≤ s) (hu : s ≤ 1) (hv : 0 ≤ v)
    (hf : ∀ x, f x ≤ 3) (hh : P.mean (fun x => (g x)^2) ≤ v)
    (he : P.mean (fun x => f x * g x) ≤ 2 * v) :
    P.mean (fun x => f x * (2*s*g x + (g x)^2)) ≤ 7 * v := by
  refine le_trans (b := P.mean (fun x => 2*s*(f x*g x) + 3*(g x)^2)) (P.mono fun x => ?_) ?_
  · linarith only [mul_le_mul_of_nonneg_right (hf x) (sq_nonneg (g x))]
  rw [Law.plus,Law.scale,Law.scale]
  linarith only [hh,mul_le_mul_of_nonneg_left he hs,mul_le_mul_of_nonneg_right hu hv]

end Charges

end LinearCycles.ListChoice
end
