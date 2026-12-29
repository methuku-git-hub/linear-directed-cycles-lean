module

public import LinearCycles.ExploreCount

/-! A witness through any specified arc has a listed root within its size in steps of the arc adjacency graph. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

def surround (N : E → Finset E) (U : Finset E) : ℕ → Finset E
  | 0 => U
  | n+1 => surround N U n ∪ (surround N U n).biUnion N

theorem surround_le (hd : ∀ x, (N x).card ≤ d) (U : Finset E) (k : ℕ) :
    (surround N U k).card ≤ U.card * (d+1)^k := by
  induction k with
  | zero => simp [surround]
  | succ k ih =>
    let A := surround N U k
    have ha : (A.biUnion N).card ≤ A.card*d := by
      refine card_biUnion_le.trans ((sum_le_sum fun x _ => hd x).trans_eq ?_)
      rw [sum_const,smul_eq_mul]
    rw [surround,pow_succ,← mul_assoc]
    refine le_trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ha)) ?_
    rw [add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_right _ ih

theorem surround_mono (h : k ≤ m) : surround N U k ⊆ surround N U m := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => rw [surround]; exact ih.trans subset_union_left

def Symmetric (N : E → Finset E) := ∀ ⦃x y⦄, y ∈ N x → x ∈ N y

theorem Rooted.near (h : Rooted N C W) (hn : Symmetric N) (hw : W.card ≤ m)
    (hx : x ∈ W) (hu : x ∈ U) : ∃ z ∈ surround N U m, z ∈ C := by
  by_contra! he
  have hc (n : ℕ) (hm : n ≤ m) : n+1 ≤ (W ∩ surround N U n).card := by
    induction n with
    | zero => exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hu⟩⟩
    | succ n ih =>
      have hi := ih (by omega)
      let A := surround N U n
      have ha : x ∈ A := surround_mono (Nat.zero_le n) hu
      have hh : W \ A ≠ W := fun e => (mem_sdiff.mp (e.symm ▸ hx : x ∈ W \ A)).2 ha
      obtain ⟨z,hz,hz',hz''⟩ := h _ sdiff_subset hh
      have hz₀ : z ∈ A := by_contra fun h' => hz' (mem_sdiff.mpr ⟨hz,h'⟩)
      rcases hz'' with h'|⟨y,hy,hy'⟩
      · exact (he z (surround_mono (by omega : n ≤ m) hz₀) h').elim
      refine Nat.succ_le_of_lt (lt_of_le_of_lt hi (card_lt_card ?_))
      refine (ssubset_iff_of_subset (inter_subset_inter (Subset.refl W)
        (surround_mono (Nat.le_succ n)))).mpr ⟨y,?_,?_⟩
      · rw [surround]
        exact mem_inter.mpr ⟨(mem_sdiff.mp hy).1,mem_union_right _
          (mem_biUnion.mpr ⟨z,hz₀,hn hy'⟩)⟩
      exact fun h' => (mem_sdiff.mp hy).2 (mem_inter.mp h').2
  have := (hc m le_rfl).trans (card_le_card inter_subset_left)
  omega

end LinearCycles.Cascade
end
