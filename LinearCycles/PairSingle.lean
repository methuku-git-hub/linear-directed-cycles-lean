module

public import LinearCycles.PairLimit

/-! A single retained pair is below capacity. In particular the indicator functions of the reservation sets at two distinct retained sources have disjoint support. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable [Fintype I] [Fintype V] {A : Finset J} {j : J} {y : I → V → ℝ}
variable {i l : I} {c : ℝ}

theorem pair_single (hc : 0 < c) (hy : ∀ i v, 0 ≤ y i v)
    (h : limited (footprint U) (productWeight U 1 4 c y) A)
    (hi : (U i).Nonempty) (hi' : U i ⊆ A) (hl : U l ⊆ A) (hd : Disjoint (U i) (U l)) :
    ∑ v, y i v * y l v ≤ c := by
  obtain ⟨j,hj⟩ := hi
  have hh := h j (hi' hj)
  have hm : duo i l ∈ univ.filter (fun t => j ∈ footprint U t ∧ footprint U t ⊆ A) :=
    mem_filter.mpr ⟨mem_univ _,by rw [duo_foot]; exact ⟨mem_union_left _ hj,union_subset hi' hl⟩⟩
  have hx := (single_le_sum (fun t _ => product_nn U (by norm_num : (0:ℝ) < 4) hc hy t)
    hm).trans hh
  rw [duo_value,pairCharge,ite_eq_left hd,div_le_one hc] at hx
  exact hx

theorem pair_disjoint {R : I → Finset V} {B : Finset I} (h : limited (footprint (fun i : I => ({i} : Finset I)))
    (productWeight (fun i => ({i} : Finset I)) 1 4 (1/10)
      (fun i v => if v ∈ R i then (1:ℝ) else 0)) B)
    (hi : i ∈ B) (hl : l ∈ B) (hd : i ≠ l) : Disjoint (R i) (R l) := by
  let y := fun (i : I) v => if v ∈ R i then (1:ℝ) else 0
  have hn (i : I) (v : V) : 0 ≤ y i v := by unfold y; split <;> norm_num
  have hh := pair_single (fun i : I => ({i} : Finset I)) (i := i) (l := l) (by norm_num) hn h
    (singleton_nonempty _) (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hl) (by simp [hd])
  refine disjoint_left.mpr fun v hv hv' => ?_
  have he := (single_le_sum (s := univ) (fun w _ => mul_nonneg (hn i w) (hn l w))
    (mem_univ v)).trans hh
  norm_num [y,hv,hv'] at he

end LinearCycles.Allocation
end
