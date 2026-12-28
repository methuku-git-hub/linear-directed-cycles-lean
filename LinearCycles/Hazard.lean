module

public import LinearCycles.Screen

/-! Selecting a terminal length before drawing its walk. There is no
conditioning on failure of earlier subintervals of one sampled trajectory. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Restriction
open DirectedCycles Finset Real
open scoped Classical

variable {a b p : ℝ}

def hazard (t p : ℝ) := clip (2*p/t - 1)

theorem hazard_range (t p : ℝ) : 0 ≤ hazard t p ∧ hazard t p ≤ 1 := clip_mem _

theorem hazard_zero (h : 0 < a) (hp : p ≤ a/2) : hazard a p = 0 :=
  clip_zero (sub_nonpos.mpr ((div_le_iff₀ h).mpr (by linarith)))

theorem hazard_one (h : 0 < a) (hp : a ≤ p) : hazard a p = 1 :=
  clip_one (le_sub_iff_add_le.mpr ((le_div_iff₀ h).mpr (by linarith)))

theorem hazard_continuous (a : ℝ) : Continuous (hazard a) :=
  clip_continuous.comp (((continuous_const.mul continuous_id).div_const a).sub continuous_const)

def survival (h : ℕ → ℝ) (n : ℕ) := ∏ i ∈ range n, (1 - h i)
def stop (h : ℕ → ℝ) (n : ℕ) := survival h n * h n

variable {n N : ℕ} {h : ℕ → ℝ}

theorem survive_zero (h : ℕ → ℝ) : survival h 0 = 1 := by simp [survival]

theorem survive_next (h : ℕ → ℝ) (n : ℕ) :
    survival h (n+1) = survival h n * (1 - h n) := prod_range_succ _ _

theorem survive_mem (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1) (n : ℕ) :
    0 ≤ survival h n ∧ survival h n ≤ 1 := by
  induction n with
  | zero => rw [survive_zero]; norm_num
  | succ n ih =>
    rw [survive_next]
    exact ⟨mul_nonneg ih.1 (sub_nonneg.mpr (hh n).2),
      (mul_le_of_le_one_right ih.1 (sub_le_self 1 (hh n).1)).trans ih.2⟩

theorem stop_sum (h : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, stop h n = 1 - survival h N := by
  have hh (i : ℕ) : stop h i = survival h i - survival h (i+1) := by
    rw [stop,survive_next]; ring
  simp_rw [hh]
  rw [sum_range_sub',survive_zero]

theorem earlier (hn : survival h n ≠ 0) (i : ℕ) (hi : i < n) : h i ≠ 1 := by
  intro he
  exact hn (prod_eq_zero (mem_range.mpr hi) (by rw [he,sub_self]))

theorem terminal_norm (h : ℕ → ℝ) (hn : n < N) (he : h n = 1) :
    ∑ i : Fin N, stop h i.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (stop h),stop_sum]
  have hz : survival h N = 0 := prod_eq_zero (mem_range.mpr hn) (by rw [he,sub_self])
  rw [hz,sub_zero]

theorem terminal_mass {t q : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hs : stop (fun i => hazard (t i) (q i)) n ≠ 0) :
    t n/2 < q n ∧ ∀ i < n, q i < t i := by
  refine ⟨lt_of_not_ge (fun he => right_ne_zero_of_mul hs (hazard_zero (ht _) he)),?_⟩
  intro i hi
  exact lt_of_not_ge (fun he => earlier (left_ne_zero_of_mul hs) i hi (hazard_one (ht _) he))

end LinearCycles.Restriction
end
