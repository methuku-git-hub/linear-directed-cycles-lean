module

public import LinearCycles.ExitBinomial

/-! Costs after paying for prescribed images and for vertex sets of a given size. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour.Mix
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}
open Law Tests

variable {r : ℝ}
set_option exponentiation.threshold 1000 in
theorem eight_price (a : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    ↑((1000*a).choose (800*a)) * r^(800*a) ≤ r^(6*a) := by
  refine (mul_le_mul_of_nonneg_right (eight_cost a) (by positivity : 0 ≤ r^(800*a))).trans ?_
  rw [pow_mul,pow_mul,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h : (15:ℝ)^200 * r^794 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' 794)
      (by positivity : (0:ℝ) ≤ 15^200)).trans ?_
    norm_num
  rw [show 800 = 794+6 by rfl,pow_add,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h

theorem tiny_price (a : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1/10^9) :
    ↑((1000*a).choose (10*a)) * r^(10*a) ≤ r^(6*a) := by
  refine (mul_le_mul_of_nonneg_right (tiny_cost a) (by positivity : 0 ≤ r^(10*a))).trans ?_
  rw [pow_mul,pow_mul,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h : (300:ℝ)^10 * r^4 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' 4)
      (by positivity : (0:ℝ) ≤ 300^10)).trans ?_
    norm_num
  rw [show 10 = 4+6 by rfl,pow_add r,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h

theorem all_price {a b : ℕ} (ha : 0 < a) (hb : 2*a ≤ b) :
    ↑(b.choose a) * ((a:ℝ)/b)^(6*a) ≤ (1/10:ℝ)^a := by
  have hp : 0 < (a:ℝ) := by positivity
  have h : 2 * (a:ℝ) ≤ b := by exact_mod_cast hb
  have hq : 0 < (b:ℝ) := by linarith
  have hr : (a:ℝ)/b ≤ 1/2 := by rw [div_le_div_iff₀ hq (by norm_num)]; linarith
  have hu := choose_cost b a (u := (b:ℝ)/a) (by positivity) (by rw [div_mul_cancel₀ _ hp.ne'])
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ ((a:ℝ)/b)^(6*a))).trans ?_
  rw [pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 6 = 5+1 by rfl,pow_succ,mul_left_comm,mul_assoc 3,
    show (b:ℝ)/a * (a/b) = 1 by field_simp,mul_one]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 5)
    (by norm_num : (0:ℝ) ≤ 3)).trans (by norm_num)

end LinearCycles.Tour.Mix
end
