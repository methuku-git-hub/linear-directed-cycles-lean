module

public import LinearCycles.Law

/-! Insert crossing tests in order of increasing rank. In each charge one
may retain the tests known to precede it, with no ordering needed within a rank. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {I : Type} [DecidableEq I] {T S : Finset I} {f : I → ℝ}

theorem ordered_loss (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (rank : I → ℕ) (A : I → Finset I) (hd : Disjoint T S)
    (ha : ∀ i ∈ S, ∀ j ∈ A i, j ∈ T ∨ (j ∈ S ∧ rank j < rank i)) :
    (∏ i ∈ T, f i) - (∏ i ∈ T ∪ S, f i) ≤
    ∑ i ∈ S, (1-f i) * ∏ j ∈ A i, f j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|hs
    · simp [e]
    obtain ⟨x,hx,hm⟩ := exists_max_image S rank hs
    have ht : x ∉ T := fun h => disjoint_left.mp hd h hx
    have hp (i) (hi : i ∈ S) (j) (hj : j ∈ A i) :
        j ∈ T ∨ (j ∈ S.erase x ∧ rank j < rank i) := by
      rcases ha i hi j hj with h|⟨h,h'⟩
      · exact Or.inl h
      exact Or.inr ⟨mem_erase.mpr ⟨fun he => by subst j; exact (hm i hi).not_gt h',h⟩,h'⟩
    have hb := ih (S.erase x) (erase_ssubset hx) (hd.mono_right (erase_subset _ _))
      (fun i hi => hp i (mem_of_mem_erase hi))
    have hsub : A x ⊆ T ∪ S.erase x := by
      intro i hi
      exact mem_union.mpr ((hp x hx i hi).imp_right And.left)
    have hw := prod_anti_set_of_le_one₀ (fun i => (hf i).1) (fun i => (hf i).2) hsub
    have he : (∏ i ∈ T ∪ S, f i) = f x * ∏ i ∈ T ∪ S.erase x, f i := by
      conv_lhs => rw [← insert_erase hx,union_insert]
      rw [prod_insert (by simp [ht])]
    rw [he,← add_sum_erase _ _ hx]
    linarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr (hf x).2)]

end LinearCycles.Intervals
end
