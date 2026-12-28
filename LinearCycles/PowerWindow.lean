module

public import LinearCycles.WindowSmooth
public import LinearCycles.ScaleRoot

/-! Window dimensions and bounds for the score and the inclination. All the powers are rounded through one common integer. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}

def powers (t : ℕ) : Window where
  left := t^100
  right := t^30
  incline := 1/(100*(t:ℝ)^10)
  depth := max 1 ((t:ℝ)^4)
  up := by positivity
  pos := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem powers_short (ht : 10 ≤ t) (hb : 101 ≤ B) (hr : t^B ≤ R) :
    (powers t).short R := by
  have h : 1 ≤ t := by omega
  have h₁ := pow_le_pow_right₀ h (by decide : 30 ≤ 100)
  have h₂ := one_le_pow₀ (n := 100) h
  have h₃ := Nat.mul_le_mul_left (t^100) ht
  have h₄ := (pow_le_pow_right₀ h hb).trans hr
  rw [show 101=100+1 from rfl,pow_succ] at h₄
  change 2*(t^100+t^30+2) ≤ R
  omega

theorem depth_eq (ht : 1 ≤ (t:ℝ)) : (powers t).depth = (t:ℝ)^4 :=
  max_eq_right (one_le_pow₀ ht)

theorem power_tiny {x : ℝ} (hx : (10^24:ℝ)^10 ≤ x) :
    x ^ ((9:ℝ)/10) ≤ x / 10^24 := by
  have hp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hh := rpow_le_rpow (by norm_num : 0 ≤ ((10:ℝ)^24)^10) hx
    (by norm_num : (0:ℝ) ≤ 1/10)
  rw [← rpow_natCast_mul (by norm_num)] at hh
  norm_num at hh
  rw [show (9:ℝ)/10 = 1-1/10 by norm_num,rpow_sub hp,rpow_one]
  exact div_le_div_of_nonneg_left hp.le (by norm_num) (by norm_num; exact hh)

theorem incline_tiny (ht : 10^24 ≤ (t:ℝ)) : (powers t).incline ≤ 1/10^24 :=
  one_div_le_one_div_of_le (by norm_num)
    (ht.trans (by linarith [le_self_pow₀ (by linarith : 1 ≤ (t:ℝ)) (by decide : (10:ℕ) ≠ 0)]))

theorem tiny_cost (hr : 1 ≤ R) (ht : (10^24:ℝ)^10 ≤ t)
    (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24) (ha : α ≤ 1/10^24) (he : ε ≤ 1/10^24) :
    score α t + baseCost C R t ε + baseCost C R t ε + 2*(1+log R) +
      (powers t).incline*t ≤ 1/10^21 * t := by
  unfold ratioLimit at hl
  rw [log_pow,Nat.cast_add] at hl
  push_cast at hl
  have h := log_nonneg (show 1 ≤ (R:ℝ) by exact_mod_cast hr)
  have hn := Nat.cast_nonneg (α := ℝ) t
  have h₁ := mul_le_mul_of_nonneg_right ha hn
  have h₂ := mul_le_mul_of_nonneg_right he hn
  have h₃ := mul_le_mul_of_nonneg_right (incline_tiny (t := t) (by linarith)) hn
  have hm := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)
  unfold score baseCost
  linarith [power_tiny ht]

end LinearCycles.Pieces
end
