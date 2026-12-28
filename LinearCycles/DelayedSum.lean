module

public import LinearCycles.DelayBound

/-! A finite convolution estimate for the expected charges. Any summable majorant of the cost of one sufficiently long gap can be used. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Encounters
open Finset Real
open scoped Classical

variable {f g : ℕ → ℝ} {i j k m n d N : ℕ} {M θ x y z : ℝ}

variable {Y T : ℕ → ℝ}

def tail (T : ℕ → ℝ) (d N : ℕ) := ∑ k ∈ Icc d N, T k

theorem suffix_sum (ht : ∀ i, 0 ≤ T i) (i N : ℕ) :
    ∑ m ∈ range (N+1), (if i+d ≤ m then T (m-i) else 0) ≤ tail T d N := by
  rw [← sum_filter]
  let U := (range (N+1)).filter fun m => i+d ≤ m
  have hin : Set.InjOn (fun m => m-i) (↑U : Set ℕ) := by
    intro m hm n hn he
    have ha := (mem_filter.mp hm).2
    have hb := (mem_filter.mp hn).2
    change m-i = n-i at he
    omega
  have hs : U.image (fun m => m-i) ⊆ Icc d N := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨hn,hd⟩ := mem_filter.mp hm
    have := mem_range.mp hn
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (f := T) hs (fun _ _ _ => ht _))
  exact (sum_image hin).symm

theorem delayed_sum (hd : 1 ≤ d) (ht : ∀ i, 0 ≤ T i) (hb : tail T d N ≤ 1/2)
    (hy : ∀ i ≤ N, 0 ≤ Y i) (h₀ : Y 0 ≤ 3) (hz : ∀ i, 0 < i → i < d → i ≤ N → Y i = 0)
    (h : ∀ m, d ≤ m → m ≤ N → Y m ≤ ∑ i ∈ range (m-d+1), Y i * T (m-i)) :
    ∑ m ∈ range (N+1), Y m ≤ 6 := by
  let C := fun m i => Y i * (if i+d ≤ m then T (m-i) else 0)
  have hc : ∀ m ≤ N, Y m ≤ (if m = 0 then 3 else 0) + ∑ i ∈ range (N+1), C m i := by
    intro m hm
    unfold C
    simp only [mul_ite,mul_zero,← sum_filter]
    by_cases hx : d ≤ m
    · have he : (range (N+1)).filter (fun i => i+d ≤ m) = range (m-d+1) := by
        ext; simp only [mem_filter,mem_range]; omega
      rw [he,ite_eq_right (by omega : m ≠ 0),zero_add]
      exact h _ hx hm
    have he : (range (N+1)).filter (fun i => i+d ≤ m) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have := (mem_filter.mp hi).2
      omega
    rw [he,sum_empty,add_zero]
    split
    next hm => subst m; exact h₀
    rw [hz _ (by omega) (by omega) hm]
  have hh := sum_le_sum (s := range (N+1)) fun i hi => hc i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_range.mpr (by omega)),sum_comm] at hh
  have he : ∑ i ∈ range (N+1), ∑ m ∈ range (N+1), C m i ≤
      (∑ i ∈ range (N+1), Y i) * (1/2) := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    unfold C
    rw [← mul_sum]
    have hl := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mul_le_mul_of_nonneg_left ((suffix_sum ht i N).trans hb) (hy i hl)
  linarith only [hh,he]

end LinearCycles.Encounters
end
