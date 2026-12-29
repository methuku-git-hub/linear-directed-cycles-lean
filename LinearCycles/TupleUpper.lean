module

public import LinearCycles.TupleWeights

/-! Bound incidence by identifying one position containing the specified source. The other entries can be summed independently after removing the disjointness restriction. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable [Fintype I] {A : Finset I} {i : I} {j : J} {t : Fin n → I}

def focus (f : I → ℝ) (j : J) (a l : Fin (n+1)) (i : I) :=
  if l = a then (if j ∈ U i then f i else 0) else f i

omit [Fintype I] in
theorem focus_nn (hf : ∀ i, 0 ≤ f i) (j : J) (a l : Fin (n+1)) (i : I) :
    0 ≤ focus U f j a l i := by
  unfold focus
  split <;> [split; skip] <;> simp [hf]

theorem focus_total (f : I → ℝ) (j : J) (a : Fin (n+1)) :
    ∑ t : Fin (n+1) → I, ∏ l, focus U f j a l (t l) =
      through U f j * (∑ i, f i)^n := by
  rw [← Fintype.prod_sum (focus U f j a),← mul_prod_erase _ _ (mem_univ a)]
  have he : ∏ l ∈ univ.erase a, ∑ i, focus U f j a l i =
      ∏ _l ∈ univ.erase a, ∑ i, f i := by
    refine prod_congr rfl fun l hl => sum_congr rfl fun i _ => ?_
    exact ite_eq_right (mem_erase.mp hl).1
  rw [he,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.add_sub_cancel,through,sum_filter]
  simp only [focus,ite_true]

theorem through_upper (hf : ∀ i, 0 ≤ f i) (j : J) (n : ℕ) :
    through (footprint U (n := n+1)) (ticket U f univ) j ≤
      (n+1:ℝ)*(through U f j * (∑ i, f i)^n) := by
  calc
    _ ≤ ∑ t : Fin (n+1) → I, ∑ a, ∏ l, focus U f j a l (t l) := by
      rw [through,sum_filter]
      refine sum_le_sum fun t _ => ?_
      have hn (a : Fin (n+1)) (_ : a ∈ univ) : 0 ≤ ∏ l, focus U f j a l (t l) :=
        prod_nonneg fun l _ => focus_nn U hf j a l _
      split
      next h =>
        obtain ⟨a,ha⟩ := (at_tuple U t j).mp h
        refine le_trans ?_ (single_le_sum hn (mem_univ a))
        unfold ticket
        split
        · exact le_of_eq (prod_congr rfl fun l _ => by
            by_cases he : l = a
            · subst l; simp [focus,ha]
            simp [focus,he])
        exact hn a (mem_univ _)
      exact sum_nonneg hn
    _ = _ := by
      rw [sum_comm]
      simp only [focus_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end LinearCycles.Allocation
end
