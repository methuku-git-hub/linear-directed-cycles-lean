module

public import LinearCycles.VisitHistory

/-! A deterministic exponential moment is bounded by a sum of single encounters carrying the delayed exponential weight. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Encounters
open Finset Real
open scoped Classical

variable {f g : ℕ → ℝ} {i j k m n d N : ℕ} {M θ x y z : ℝ}

theorem exp_step (x y : ℝ) : exp (x+y) ≤ exp x + y * exp (x+y) := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (exp_pos (x+y)).le
  rw [← exp_add,add_neg_cancel_right] at hh
  linarith

theorem delayed_step (hm : 1 ≤ M) (hd : 1 ≤ d)
    (hf : ∀ i, 1 ≤ i → i ≤ n+1 → 0 ≤ f i ∧ f i ≤ M) (hn : d ≤ n+1) :
    exp (rate M d * total f (n+1)) ≤ exp (rate M d * total f n) + charge M d f (n+1) := by
  obtain ⟨h₀,h₁,h₂⟩ := rate_small hm hd
  have hh := total_increase (fun i hi hu => (hf i hi hu).2) (zero_le_one.trans hm) d
  have he := mul_le_mul_of_nonneg_left hh h₀
  rw [mul_add] at he
  have hu : exp (rate M d * total f (n+1)) ≤ exp (rate M d * total f (n+1-d)) * 3 := by
    refine (exp_le_exp.mpr (he.trans (add_le_add_right h₁ _))).trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (exp_pos _).le
  have hs := exp_step (rate M d * total f n) (rate M d * f (n+1))
  have hv : total f (n+1) = total f n + f (n+1) := sum_range_succ _ _
  rw [← mul_add,← hv] at hs
  rw [charge,ite_eq_right (Nat.succ_ne_zero n),ite_eq_left hn]
  refine hs.trans (add_le_add_right ?_ _)
  have hq := (hf (n+1) (by omega) le_rfl).1
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg h₀ hq),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hq (exp_pos (rate M d * total f (n+1-d))).le)]

theorem delay_bound (hm : 1 ≤ M) (hd : 1 ≤ d)
    (hf : ∀ i, 1 ≤ i → i ≤ n → 0 ≤ f i ∧ f i ≤ M) :
    exp (rate M d * total f n) ≤ ∑ i ∈ range (n+1), charge M d f i := by
  induction n with
  | zero => norm_num [total]
  | succ n ih =>
    by_cases hn : d ≤ n+1
    · rw [sum_range_succ]
      exact (delayed_step hm hd hf hn).trans (add_le_add_left (ih fun _ hi hu =>
        hf _ hi (by omega)) _)
    have hh := total_increase (fun i hi hu => (hf i hi hu).2) (zero_le_one.trans hm) d
    rw [Nat.sub_eq_zero_of_le (lt_of_not_ge hn).le,show total f 0 = 0 by simp [total],zero_add] at hh
    obtain ⟨h₀,h₁,_⟩ := rate_small hm hd
    refine (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hh h₀).trans h₁)).trans
      (Real.exp_one_lt_three.le.trans ?_)
    rw [← charge_start M d f]
    refine single_le_sum (f := charge M d f) ?_ (mem_range.mpr (by omega))
    intro i hi
    have := mem_range.mp hi
    unfold charge
    split_ifs <;> norm_num
    omega

end LinearCycles.Encounters
end
