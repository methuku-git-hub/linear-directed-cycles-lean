module

public import LinearCycles.PowerWindow

/-! The slope gives a net rise of at least the 89th power of the base, whereas each upward jump costs at most one base. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}

variable (ht : 10^24 ≤ (t:ℝ)) (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24)
include ht hl

theorem power_jump : jump (powers t) (ratioLimit R C) ≤ t := by
  unfold jump
  linarith [incline_tiny ht]

theorem power_net : (t:ℝ)^89 ≤ net (powers t) (ratioLimit R C) := by
  have hp : 0 < (t:ℝ) := by linarith
  have hn : 1 ≤ (t:ℝ) := by linarith
  have hv : (powers t).incline * ((powers t).left:ℝ) = (t:ℝ)^90/100 := by
    change 1/(100*(t:ℝ)^10) * ((t^100 : ℕ):ℝ) = _
    rw [Nat.cast_pow]
    field_simp
  have hh : 2*(t:ℝ)^89 ≤ (t:ℝ)^90/100 := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 200 ≤ (t:ℝ)) (by positivity : 0 ≤ (t:ℝ)^89)]
  have hx : 10*(t:ℝ)^30 ≤ (t:ℝ)^89 := by
    refine le_trans ?_ (pow_le_pow_right₀ hn (by decide : 31 ≤ 89))
    rw [pow_succ' (t:ℝ) 30]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  unfold net
  rw [hv,show (powers t).right=t^30 from rfl,Nat.cast_pow]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    le_self_pow₀ hn (by decide : (30:ℕ) ≠ 0)]

theorem power_mass :
    2*jump (powers t) (ratioLimit R C)*(10^21*(powers t).depth) ≤
      net (powers t) (ratioLimit R C) := by
  have hn : 1 ≤ (t:ℝ) := by linarith
  rw [depth_eq hn]
  refine le_trans ?_ (power_net ht hl)
  refine le_trans ?_ (pow_le_pow_right₀ hn (by decide : 6 ≤ 89))
  linarith [mul_le_mul_of_nonneg_right (power_jump ht hl) (by positivity : 0 ≤ (t:ℝ)^4),
    mul_le_mul_of_nonneg_right (by linarith : 2*10^21 ≤ (t:ℝ)) (by positivity : 0 ≤ (t:ℝ)^5)]

theorem power_shift :
    t*jump (powers t) (ratioLimit R C) ≤ 1/10^10*(powers t).depth := by
  have hn : 1 ≤ (t:ℝ) := by linarith
  rw [depth_eq hn]
  have hx := ht.trans (le_self_pow₀ hn (by decide : (2:ℕ) ≠ 0))
  linarith [mul_le_mul_of_nonneg_right (by linarith : 10^10 ≤ (t:ℝ)^2) (by positivity : 0 ≤ (t:ℝ)^2),
    mul_le_mul_of_nonneg_left (power_jump ht hl) (Nat.cast_nonneg t)]

end LinearCycles.Pieces
end
