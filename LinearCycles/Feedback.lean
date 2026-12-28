module

public import LinearCycles.Law

/-! The bounded-slope quadratic and the feedback calculation of Section 7.
Here r is the square of the second scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open Finset

def clip (x : ℝ) : ℝ := min 1 (max 0 x)

theorem clip_mem (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clip_eq {x : ℝ} (hl : 0 ≤ x) (hh : x ≤ 1) : clip x = x := by
  rw [clip,max_eq_right hl,min_eq_right hh]

theorem clip_lipschitz (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  unfold clip
  rw [abs_le]
  have h := abs_le.mp (le_refl |x-y|)
  constructor <;>
    simp only [min_def,max_def] <;> split_ifs <;> linarith [abs_nonneg (x-y)]

theorem projection (x : ℝ) {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) :
    (x - clip x) * (u - clip x) ≤ 0 := by
  rcases le_total x 0 with h | h
  · simp [clip,max_eq_left h,mul_nonpos_of_nonpos_of_nonneg h hu.1]
  rcases le_total x 1 with k | k
  · simp [clip_eq h k]
  rw [clip,max_eq_right h,min_eq_left k]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k) (sub_nonpos.mpr hu.2)

/-- The clipping error can be charged to the nonnegative residual. -/
theorem clip_square {s e : ℝ} (he : 0 ≤ e) (x : ℝ) :
    clip (s+x+e)^2 - s^2 ≤ 2*s*x + x^2 + 2*e := by
  have h : clip (s+x)^2 ≤ (s+x)^2 := by
    have hl : clip (s+x) ≤ |s+x| :=
      (min_le_right _ _).trans (max_le (abs_nonneg _) (le_abs_self _))
    nlinarith [sq_abs (s+x),(clip_mem (s+x)).1]
  have hd := clip_lipschitz (s+x+e) (s+x)
  rw [add_sub_cancel_left,abs_of_nonneg he] at hd
  have h1 := clip_mem (s+x)
  have h2 := clip_mem (s+x+e)
  have hu := mul_le_mul ((le_abs_self _).trans hd)
    (show clip (s+x+e) + clip (s+x) ≤ 2 by linarith)
    (by linarith : 0 ≤ clip (s+x+e) + clip (s+x)) he
  linarith

namespace Feedback

def energy (r x : ℝ) := 2*x*clip (r*x) - clip (r*x)^2 / r
def slope (r x : ℝ) := 2*clip (r*x)

variable {r : ℝ}

theorem piecewise (hr : 0 < r) (x : ℝ) :
    energy r x = if x ≤ 0 then 0 else if x ≤ r⁻¹ then r*x^2 else 2*x - r⁻¹ := by
  unfold energy
  split
  next h =>
    have h' := mul_nonpos_of_nonneg_of_nonpos hr.le h
    simp [clip,max_eq_left h']
  next h =>
    have hx := lt_of_not_ge h
    split
    next e =>
      rw [clip_eq (mul_pos hr hx).le (by rw [mul_comm]; rw [← one_div] at e; exact (le_div_iff₀ hr).mp e)]
      field_simp
      ring
    next e =>
      have hh : 1 ≤ r*x := by
        rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hr).mp (le_of_not_ge e)
      rw [clip,max_eq_right (mul_pos hr hx).le,min_eq_left hh,one_pow,mul_one,one_div]

theorem optimal (hr : 0 < r) (x : ℝ) {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) :
    2*x*u - u^2/r ≤ energy r x - (u - clip (r*x))^2 / r := by
  unfold energy
  have h := projection (r*x) hu
  field_simp
  rw [mul_comm r x] at h
  linarith

theorem sandwich (hr : 0 < r) (x y : ℝ) :
    energy r x + slope r x * (y-x) ≤ energy r y ∧
    energy r y ≤ energy r x + slope r x * (y-x) + r*(y-x)^2 := by
  constructor
  · have h := optimal hr y (clip_mem (r*x))
    have hh := div_nonneg (sq_nonneg (clip (r*x) - clip (r*y))) hr.le
    unfold slope
    rw [energy]
    linarith
  have h := optimal hr x (clip_mem (r*y))
  have he : 2*(y-x)*(clip (r*y) - clip (r*x)) ≤
      (clip (r*y) - clip (r*x))^2/r + r*(y-x)^2 := by
    field_simp
    linarith [sq_nonneg (clip (y*r) - clip (x*r) - r*(y-x))]
  rw [energy,slope]
  linarith

theorem linear_lower (hr : 0 < r) (x : ℝ) : 2*x - r⁻¹ ≤ energy r x := by
  have h := optimal hr x (u := 1) ⟨zero_le_one,le_rfl⟩
  rw [mul_one,one_pow,one_div] at h
  linarith [div_nonneg (sq_nonneg (1 - clip (r*x))) hr.le]

end Feedback
end LinearCycles
end
