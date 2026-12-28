module

public import LinearCycles.PowerWindow

/-! Bound the concave part of the score using its value divided by the length. This avoids differentiation and keeps the short and the long powers separate. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}
variable {x y : ℝ} {j m : ℕ}

theorem share (hx : 0 < x) :
    x ^ ((9:ℝ)/10) = x / x ^ ((1:ℝ)/10) := by
  rw [show (9:ℝ)/10=1-1/10 by norm_num,rpow_sub hx,rpow_one]

theorem root_lower (hx : 0 ≤ x) (hy : x^10 ≤ y) :
    x ≤ y^((1:ℝ)/10) := by
  have hh := rpow_le_rpow (by positivity) hy (by norm_num : (0:ℝ) ≤ 1/10)
  rw [← rpow_natCast_mul hx] at hh
  norm_num at hh
  exact hh

theorem score_slope (hp : 0 < x) (hx : x^10 ≤ (m:ℝ)) (α : ℝ) (j : ℕ) :
    score α (m+j) - score α m ≤ α*j + j/x := by
  have hm : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hx
  have hv : (m:ℝ) ≤ m+(j:ℝ) := by simp
  have hu := rpow_le_rpow hm.le hv (by norm_num : (0:ℝ) ≤ 1/10)
  have hh := div_le_div_of_nonneg_left (add_nonneg hm.le (Nat.cast_nonneg j))
    (by positivity) hu
  conv_rhs at hh => rw [add_div]
  unfold score
  rw [Nat.cast_add,share hm,share (hm.trans_le hv)]
  linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j) hp (root_lower hp.le hx)]

theorem score_from_below (hp : 0 < x) (hx : (j:ℝ) ≤ x^10) (α : ℝ) :
    α*j+j/x ≤ score α j := by
  unfold score
  apply add_le_add le_rfl
  rcases (Nat.cast_nonneg (α := ℝ) j).eq_or_lt with he|he
  · rw [← he,zero_div]; positivity
  have hh := rpow_le_rpow he.le hx (by norm_num : (0:ℝ) ≤ 1/10)
  rw [← rpow_natCast_mul hp.le] at hh
  norm_num at hh
  rw [share he]
  exact div_le_div_of_nonneg_left he.le (by positivity) hh

end LinearCycles.Pieces
end
