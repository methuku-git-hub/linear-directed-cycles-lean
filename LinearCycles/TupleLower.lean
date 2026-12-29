module

public import LinearCycles.TupleWeights

/-! If the retained load is large at one site, start with any positive contributor. At most two sources per object and the bound per source leave enough mass to extend the tuple. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable [Fintype I] {A : Finset I} {i : I} {j : J} {t : Fin n → I}

omit [Fintype I] in
theorem rank_two_meets (hu : ∀ i, (U i).card ≤ 2)
    (hf : ∀ i, 0 ≤ f i) (hb : 0 ≤ b) (hc : ∀ j, ∑ i ∈ A with j ∈ U i, f i ≤ b) (i : I) :
    ∑ l ∈ A with ¬Disjoint (U i) (U l), f l ≤ 2*b := by
  calc
    _ ≤ ∑ l ∈ A, ∑ j ∈ U i, if j ∈ U l then f l else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun l _ => ?_
      have hp (j) (_ : j ∈ U i) : 0 ≤ if j ∈ U l then f l else 0 :=
        by split <;> simp [hf]
      split
      next he =>
        obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp he
        exact (ite_eq_left hj').symm.trans_le (single_le_sum hp hj)
      exact sum_nonneg hp
    _ = ∑ j ∈ U i, ∑ l ∈ A with j ∈ U l, f l := by rw [sum_comm]; simp [sum_filter]
    _ ≤ _ := by
      refine (sum_le_sum fun j _ => hc j).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu i) hb

omit [Fintype I] in
theorem rest_lower (hu : ∀ i, (U i).card ≤ 2) (hf : ∀ i, 0 ≤ f i)
    (hb : 0 ≤ b) (hc : ∀ j, ∑ i ∈ A with j ∈ U i, f i ≤ b)
    (hr : 0 ≤ r) (h : 4*(n:ℝ)*b ≤ r) (hl : r ≤ ∑ i ∈ A, f i) (i : I) :
    (r/2)^n ≤ moment U f n (rest U A i) := by
  have hm := rank_two_meets U hu hf hb hc
  refine lower U f f hf (fun _ => le_rfl) (by positivity) (by positivity : 0 ≤ 2*b) n _ ?_ ?_
  · intro l
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      fun j _ _ => hf j).trans (hm l)
  have hs := sum_filter_add_sum_filter_not A (fun l => Disjoint (U i) (U l)) f
  unfold rest
  linarith only [h,hl,hs,hm i]

theorem through_lower (hu : ∀ i, (U i).card ≤ 2) (hf : ∀ i, 0 ≤ f i)
    (hb : 0 ≤ b) (hc : ∀ j, ∑ i ∈ A with j ∈ U i, f i ≤ b)
    (hr : 0 ≤ r) (h : 4*(n:ℝ)*b ≤ r) (hl : r ≤ ∑ i ∈ A, f i) (hi : i ∈ A) (hj : j ∈ U i) :
    f i * (r/2)^n ≤ through (footprint U (n := n+1)) (ticket U f A) j :=
  (mul_le_mul_of_nonneg_left (rest_lower U hu hf hb hc hr h hl i) (hf i)).trans
    (ticket_through U hf hi hj n)

end LinearCycles.Allocation
end
