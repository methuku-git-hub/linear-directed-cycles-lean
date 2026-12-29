module

public import LinearCycles.IntoSet
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit binomial bounds for the two density thresholds on mandatory exits. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour.Mix
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}
open Law Tests

open Real

theorem choose_cost (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) (hn : (n:ℝ) ≤ u*k) :
    (n.choose k : ℝ) ≤ (3*u)^k := by
  refine (Nat.choose_le_pow_div (α := ℝ) k n).trans ?_
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn k)
    (by positivity : (0:ℝ) ≤ k.factorial)).trans ?_
  rw [mul_pow,mul_div_assoc,mul_comm (3:ℝ),mul_pow]
  refine mul_le_mul_of_nonneg_left ((Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k).trans ?_)
    (by positivity)
  rw [← mul_one (k:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _

theorem eight_cost (a : ℕ) :
    (((1000*a).choose (800*a)):ℝ) ≤ (15:ℝ)^(200*a) := by
  rw [Nat.choose_symm_of_eq_add (b := 200*a) (by omega : 1000*a = 800*a + 200*a)]
  rw [show (15:ℝ) = 3*5 by norm_num]
  exact (choose_cost (1000*a) (200*a) (u := 5) (by norm_num) (by push_cast; linarith))

theorem tiny_cost (a : ℕ) :
    (((1000*a).choose (10*a)):ℝ) ≤ (300:ℝ)^(10*a) := by
  rw [show (300:ℝ) = 3*100 by norm_num]
  exact (choose_cost (1000*a) (10*a) (u := 100) (by norm_num) (by push_cast; linarith))

end LinearCycles.Tour.Mix
end
