module

public import LinearCycles.SafeTags

/-! Write internal taxes in the original coordinates. Disjoint intervals can be charged together, even with a gap between them. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} {x : List A} {i j k l m : ℕ}
variable (tag : A → ℕ)

theorem tax_part (hi : i ≤ j) (hj : j ≤ x.length) :
    taxSum tag (part x i j) = ∑ c ∈ Ico i (j-1), (atTag tag x c : ℝ) := by
  rw [taxSum,part_length _ _ hj,sum_Ico_eq_sum_range,show j-i-1=j-1-i by omega]
  refine sum_congr rfl fun c hc => ?_
  have := mem_range.mp hc
  rw [tag_part hi (by omega)]

theorem tax_two (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ l) (hl : l ≤ x.length) :
    taxSum tag (part x i j) + taxSum tag (part x k l) ≤ taxSum tag (part x i l) := by
  rw [tax_part tag hi (by omega),tax_part tag hk hl,tax_part tag (by omega) hl]
  have hd : Disjoint (Ico i (j-1)) (Ico k (l-1)) := by
    simp only [disjoint_left,mem_Ico]
    omega
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (Ico_subset_Ico le_rfl (by omega)) (Ico_subset_Ico (by omega) le_rfl))
    (fun _ _ _ => Nat.cast_nonneg _)

theorem tax_seam (hi : i < j) (hj : j < k) (hk : k ≤ x.length) :
    taxSum tag (part x i j) + atTag tag x (j-1) + taxSum tag (part x j k) =
      taxSum tag (part x i k) := by
  let f := fun c => (atTag tag x c : ℝ)
  have hh : Ico (j-1) j = {j-1} := by ext; simp only [mem_Ico,mem_singleton]; omega
  have he := sum_Ico_consecutive f (by omega : i ≤ j-1) (by omega : j-1 ≤ j)
  rw [hh,sum_singleton] at he
  rw [tax_part tag hi.le (by omega),tax_part tag hj.le hk,tax_part tag (by omega) hk]
  exact (congrArg (· + ∑ c ∈ Ico j (k-1), f c) he).trans
    (sum_Ico_consecutive f hi.le (by omega))

end LinearCycles.Intervals
end
