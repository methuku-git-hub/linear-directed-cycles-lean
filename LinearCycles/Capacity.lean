module

public import LinearCycles.Allocate

/-! The total value of the tests meeting any one test is bounded by
the square of the rank times the largest value of a choice. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J : Type} (U : I → Finset J)
variable [Fintype I]

def amount (r : J → ℝ) (i : I) := ∑ j ∈ U i, r j

theorem exchange [Fintype J] (r : J → ℝ) (a : I → ℝ) :
    (∑ j, r j * through U a j) = ∑ i, amount U r i * a i := by
  simp only [through,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [amount,← sum_filter,filter_mem_eq_inter,univ_inter,Finset.sum_mul]

theorem overlap {a b : I → ℝ} (h : Feasible U b a) (i : I) :
    (∑ j with ¬Disjoint (U i) (U j), a j) ≤ (U i).card := by
  calc
    _ ≤ ∑ j, ∑ x ∈ U i, if x ∈ U j then a j else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun j _ => ?_
      have hp (x) (_ : x ∈ U i) : 0 ≤ if x ∈ U j then a j else 0 :=
        by split <;> simp [h.pos]
      split
      next he =>
        obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp he
        exact (ite_eq_left hx').symm.trans_le (single_le_sum hp hx)
      exact sum_nonneg hp
    _ = ∑ x ∈ U i, through U a x := by rw [sum_comm]; simp [through,sum_filter]
    _ ≤ _ := by simpa using sum_le_sum (s := U i) (fun x _ => h.capacity x)

theorem charge (r : J → ℝ) {a b : I → ℝ} (h : Feasible U b a)
    {k ρ : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ ρ)
    (hm : ∀ i, ((U i).card : ℝ) ≤ k) (hr : ∀ j, r j ≤ ρ) (i : I) :
    ∑ j with ¬Disjoint (U i) (U j), amount U r j * a j ≤ k^2 * ρ := by
  have hu (j : I) : amount U r j ≤ k*ρ := by
    refine (sum_le_sum (s := U j) fun x _ => hr x).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hm j) hp
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hu j) (h.pos j)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((overlap U h i).trans (hm i))
    (by positivity : 0 ≤ k*ρ)).trans_eq (by ring)

end LinearCycles.Allocation
end
