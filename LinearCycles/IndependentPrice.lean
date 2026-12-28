module

public import LinearCycles.ShortLengths

/-! Replacing the restricted law on a short stretch by the independent
letters costs at most the exponential of twice the splitting error times its length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {ε : ℝ} {j : ℕ}

theorem single_lower (he : 0 ≤ ε) (hu : ε ≤ 1/2) : exp (-(2*ε)) ≤ 1-ε := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (2*ε)) (by linarith : 0 ≤ 1-ε)
  nlinarith

variable (h : D.Before ε n) (he : 0 ≤ ε) (hu : ε ≤ 1/2)
    (h₁ : ∀ x, x.length = 1 → D.test x = 1)
include h he hu h₁

omit [Fintype V] in
theorem retention (hk : k < n) : exp (-(2*ε*k)) ≤ D.sigma k := by
  induction k with
  | zero => simp [sigma,total_zero]
  | succ k ih =>
    have hh := (h _ hk).2 1 (by omega)
    change (1-ε)*D.sigma 1*D.sigma (k+1-1) ≤ D.sigma (k+1) at hh
    rw [D.sigma_one h₁,mul_one,Nat.add_sub_cancel] at hh
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm,neg_add,exp_add]
    exact (mul_le_mul (single_lower he hu) (ih (by omega)) (exp_pos _).le (by linarith)).trans hh

omit [Fintype V] in
theorem replace_prefix (hk : k+j < n) :
    D.sigma j ≤ D.sigma (k+j) * (2*exp (2*ε*k)) := by
  have hp := D.retention h he hu h₁ (show k < n by omega)
  have hx := isolate D.law D.test_unit hu (h _ hk).2 (by omega : k ≤ k+j)
  rw [Nat.add_sub_cancel_left] at hx
  change D.sigma k * D.sigma j ≤ 2*D.sigma (k+j) at hx
  have hh := (mul_le_mul_of_nonneg_right hp (h j (by omega)).1.le).trans hx
  rw [exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _)] at hh
  exact hh.trans_eq (by ring)

omit [Fintype V] in
theorem replace_middle {l : ℕ} (hk : k+j+l < n) :
    D.sigma j * D.sigma l ≤ D.sigma (k+j+l) * (4*exp (2*ε*k)) := by
  have hp := D.replace_prefix h he hu h₁ (show k+j < n by omega)
  have hx := isolate D.law D.test_unit hu (h _ hk).2 (by omega : k+j ≤ k+j+l)
  rw [Nat.add_sub_cancel_left] at hx
  change D.sigma (k+j) * D.sigma l ≤ 2*D.sigma (k+j+l) at hx
  linarith [mul_le_mul_of_nonneg_right hp (h l (by omega)).1.le,
    mul_le_mul_of_nonneg_right hx (exp_pos (2*ε*k)).le]

end LinearCycles.Intervals.Model
end
