module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A delayed exponential weight. In a sequence of bounded counts, the cost of the current count can be evaluated before a prescribed gap. This avoids a choice of separated sublists. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Encounters
open Finset Real
open scoped Classical

variable {f g : ℕ → ℝ} {i j k m n d N : ℕ} {M θ x y z : ℝ}

def total (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, f (i+1)
def rate (M : ℝ) (d : ℕ) := 1/(4*M*d)
def charge (M : ℝ) (d : ℕ) (f : ℕ → ℝ) (m : ℕ) :=
  if m = 0 then (3:ℝ)
  else if d ≤ m then f m * exp (rate M d * total f (m-d)) else 0

@[simp] theorem charge_start (M : ℝ) (d : ℕ) (f : ℕ → ℝ) : charge M d f 0 = 3 := by simp [charge]

theorem charge_nn (M : ℝ) (d : ℕ) (hf : ∀ i, 0 ≤ f i) (m : ℕ) : 0 ≤ charge M d f m := by
  unfold charge
  split_ifs <;> first | exact mul_nonneg (hf _) (exp_pos _).le | norm_num

theorem charge_agree (M : ℝ) (d : ℕ) (h : ∀ i, 0 < i → i ≤ m → f i = g i) :
    charge M d f m = charge M d g m := by
  unfold charge
  split
  · rfl
  next hm =>
    have he : total f (m-d) = total g (m-d) :=
      sum_congr rfl fun i hi => h (i+1) (by omega) (by have := mem_range.mp hi; omega)
    rw [he,h _ (by omega) le_rfl]

theorem total_increase (h : ∀ i, 1 ≤ i → i ≤ n → f i ≤ M) (hm : 0 ≤ M) (d : ℕ) :
    total f n ≤ total f (n-d) + M*d := by
  have he : range (n-d) ⊆ range n := range_mono (Nat.sub_le _ _)
  have hh := sum_le_sum (s := range n \ range (n-d)) (f := fun i => f (i+1)) (g := fun _ => M)
    (fun i hi => h _ (by omega) (mem_range.mp (mem_sdiff.mp hi).1))
  rw [sum_const,card_sdiff_of_subset he,card_range,card_range,nsmul_eq_mul] at hh
  have hu : ((n-(n-d):ℕ):ℝ) ≤ d := by exact_mod_cast (by omega : n-(n-d) ≤ d)
  unfold total
  rw [← sum_sdiff he]
  linarith only [hh,mul_le_mul_of_nonneg_right hu hm]

theorem rate_small (hm : 1 ≤ M) (hd : 1 ≤ d) : 0 ≤ rate M d ∧ rate M d * (M*d) ≤ 1 ∧
    3*rate M d ≤ 1 := by
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hq : 1 ≤ M*(d:ℝ) := one_le_mul_of_one_le_of_one_le hm hp
  have hr : 0 < 4*M*(d:ℝ) := by linarith
  unfold rate
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ hr,div_le_iff₀ hr]
  exact ⟨by positivity,by linarith,by linarith⟩

end LinearCycles.Encounters
end
