module

public import LinearCycles.TupleLower

/-! For every site, full incidence at each retained source at most one implies the desired bound on the sum of retained loads. This version uses ordered tuples and allows equality in the capacity hypothesis. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable [Fintype I] [Fintype V] {A : Finset J} {j : J} {y : I → V → ℝ}

def productWeight (n : ℕ) (a r : ℝ) (y : I → V → ℝ) (t : Fin (n+1) → I) :=
  2/(a*(r/2)^n) * ∑ v, ticket U (fun i => y i v) univ t

def limited (w : I → ℝ) (A : Finset J) :=
  ∀ j ∈ A, (∑ i with j ∈ U i ∧ U i ⊆ A, w i) ≤ 1

theorem product_nn (ha : 0 < a) (hr : 0 < r) (hy : ∀ i v, 0 ≤ y i v) (t : Fin (n+1) → I) :
    0 ≤ productWeight U n a r y t :=
  mul_nonneg (by positivity) (sum_nonneg fun v _ => ticket_nn U (fun i => hy i v) _ _)

theorem product_through (n : ℕ) (a r : ℝ) (y : I → V → ℝ) (j : J) :
    through (footprint U) (productWeight U n a r y) j =
      2/(a*(r/2)^n) * ∑ v, through (footprint U (n := n+1)) (ticket U (fun i => y i v) univ) j := by
  unfold through productWeight
  rw [← Finset.mul_sum,sum_comm]

theorem limited_through (ha : 0 < a) (hr : 0 < r) (hy : ∀ i v, 0 ≤ y i v)
    (hl : limited (footprint U) (productWeight U n a r y) A) (hj : j ∈ A) (v : V) :
    2/(a*(r/2)^n) * through (footprint U (n := n+1))
      (ticket U (fun i => y i v) (inside U A)) j ≤ 1 := by
  refine le_trans ?_ (hl j hj)
  rw [through,Finset.mul_sum,sum_filter,sum_filter]
  refine sum_le_sum fun t _ => ?_
  by_cases hm : j ∈ footprint U t ∧ footprint U t ⊆ A
  · rw [ite_eq_left hm.1,ite_eq_left hm,inside_ticket,ite_eq_left hm.2,productWeight]
    exact mul_le_mul_of_nonneg_left (single_le_sum
      (fun w _ => ticket_nn U (fun i => hy i w) univ t) (mem_univ v)) (by positivity)
  rw [ite_eq_right hm,inside_ticket]
  by_cases hs : j ∈ footprint U t
  · simp [hs,show ¬footprint U t ⊆ A from fun h => hm ⟨hs,h⟩]
  simp [hs]

theorem residual_load (hu : ∀ i, (U i).card ≤ 2) (ha : 0 < a) (hr : 0 < r) (hb : 0 ≤ b)
    (hy : ∀ i v, 0 ≤ y i v) (hy' : ∀ i v, y i v ≠ 0 → a ≤ y i v ∧ (U i).Nonempty)
    (hc : ∀ j v, ∑ i ∈ inside U A with j ∈ U i, y i v ≤ b)
    (h : 4*(n:ℝ)*b ≤ r) (hl : limited (footprint U) (productWeight U n a r y) A) (v : V) :
    ∑ i ∈ inside U A, y i v < r := by
  by_contra! hs
  obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero (hr.trans_le hs).ne'
  obtain ⟨hp,j,hj⟩ := hy' i v he
  have hj' : j ∈ A := (mem_filter.mp hi).2 hj
  have hm := through_lower U hu (fun i => hy i v) hb (fun j => hc j v) hr.le h hs hi hj
  have ht := (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (r/2)^n)).trans hm
  have hp' := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2/(a*(r/2)^n))).trans
    (limited_through U ha hr hy hl hj' v)
  rw [div_mul_cancel₀ _ (by positivity)] at hp'
  norm_num at hp'

end LinearCycles.Allocation
end
