module

public import LinearCycles.ProductTest

/-! The length two product gives the pair constraint with any positive capacity. Summing over both positions recovers the incidence on retained sources. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable [Fintype I] [Fintype V] {A : Finset J} {j : J} {y : I → V → ℝ}
variable {i l : I} {c : ℝ}

def duo (i l : I) : Fin 2 → I := prepend i (prepend l Fin.elim0)

theorem duo_total (f : (Fin 2 → I) → ℝ) :
    ∑ t, f t = ∑ i, ∑ l, f (duo i l) := by
  rw [tuple_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tuple_sum]
  refine sum_congr rfl fun l _ => ?_
  exact Fintype.sum_unique _

omit [Fintype I] in
theorem duo_foot (i l : I) : footprint U (duo i l) = U i ∪ U l := by
  rw [duo,prepend_foot,prepend_foot]
  simp [footprint]

theorem duo_ticket (f : I → ℝ) (i l : I) :
    ticket U f univ (duo i l) = if Disjoint (U i) (U l) then f i*f l else 0 := by
  rw [duo,prepend_ticket,prepend_ticket]
  simp [rest,ticket,separated,mul_ite]

def pairCharge (y : I → V → ℝ) (i l : I) :=
  if Disjoint (U i) (U l) then ∑ v, y i v*y l v else 0

theorem duo_value (c : ℝ) (y : I → V → ℝ) (i l : I) :
    productWeight U 1 4 c y (duo i l) = pairCharge U y i l / c := by
  simp only [productWeight,duo_ticket,← ite_sum_zero,pairCharge,pow_one]
  rw [show 2/((4:ℝ)*(c/2)) = c⁻¹ by
    rw [show (4:ℝ)*(c/2) = 2*c by ring,div_eq_mul_inv,mul_inv_rev]
    ring]
  rw [inv_mul_eq_div]

theorem pair_limit (hc : 0 < c)
    (h : limited (footprint U) (productWeight U 1 4 c y) A) (hj : j ∈ A) :
    (∑ i, ∑ l, if j ∈ U i ∪ U l ∧ U i ∪ U l ⊆ A then pairCharge U y i l else 0) ≤ c := by
  have hl := h j hj
  rw [sum_filter,duo_total] at hl
  simp only [duo_foot,duo_value] at hl
  apply (div_le_one hc).mp
  simp only [Finset.sum_div,ite_div,zero_div]
  exact hl

end LinearCycles.Allocation
end
