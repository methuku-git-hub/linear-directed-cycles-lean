module

public import LinearCycles.SplitLists

/-! Balance implies exact equality of the two directed weights, also for
cuts of the ambient vertex set that contain points outside the centers. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type} [Fintype V] {F r : ℕ} {X : Digraph V}
  {Z : Finset V} {A : Finset (Label V F)}
variable {W : Kernel V} {B τ : ℝ}

omit [Fintype V] in
theorem equal_halves (h : ∀ i, (∑ j ∈ Z, W i j) = ∑ j ∈ Z, W j i) (S : Finset V) :
    portion (out S true) Z W = portion (out S false) Z W := by
  have he (i j : V) :
      (if out S true i j then W i j else 0) - (if out S false i j then W i j else 0) =
      (if i ∈ S then W i j else 0) - (if j ∈ S then W i j else 0) := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [out,hi,hj]
  rw [← sub_eq_zero,portion,portion,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib,he,sum_sub_distrib]
  rw [sub_eq_zero]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simpa [hi] using h i
  simp [hi]

omit [Fintype V] in
theorem cut_mass (h : ∀ i, (∑ j ∈ Z, W i j) = ∑ j ∈ Z, W j i)
    (S : Finset V) (d : Bool) :
    (∑ e ∈ cut Z W S d, W e.1 e.2) = portion (across S) Z W / 2 := by
  have he : portion (out S true) Z W + portion (out S false) Z W = portion (across S) Z W := by
    rw [portion,portion,portion,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [out,across,hi,hj]
  rw [cut,line_sum]
  cases d <;> linarith [equal_halves h S]

omit [Fintype V] in
theorem both_cost (Z S : Finset V) (W : Kernel V) :
    portion (across S) Z W = cost S Z W := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : i ∈ S ↔ j ∈ S <;> simp [crossing,across,he]

omit [Fintype V] in
theorem cut_inter (Z S : Finset V) (W : Kernel V) (d : Bool) :
    cut Z W (Z ∩ S) d = cut Z W S d := by
  ext e
  rw [cut,cut,mem_line,mem_line]
  refine and_congr_right fun h => ?_
  obtain ⟨⟨hi,hj⟩,_⟩ := (mem_arcs e).mp h
  simp only [out,mem_inter,hi,hj,true_and]

end LinearCycles.Tests
end
