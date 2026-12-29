module

public import LinearCycles.FinalLists

/-! Compute the two directional sums for a fixed target or source. The second term for a target is charged only at its own end sites. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable (D : Lists I V Ω) (P : ∀ i, Law (Ω i)) {i j : I} {v : V}
    {q : Ω j} {a : Ω i}
omit [Fintype I] [DecidableEq I] in
theorem pair_reverse (i j : I) :
    pair P D.blocks i j = (P i).mean fun a => (P j).prob (fun q => D.blocks i j q a) := by
  simp only [pair,single,Law.prob,Law.mean,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun q _ => mul_left_comm _ _ _

omit [Fintype I] [DecidableEq I] in
theorem reverse_bound (i j : I) (a : Ω i) :
    (P j).prob (fun q => D.blocks i j q a) ≤
      ∑ v ∈ D.sites i a, ((if D.strong j v then D.hit P j v else 0) +
        if v ∈ D.ends i then D.hit P j v else 0) := by
  let U := (D.sites i a).filter fun v => D.strong j v ∨ v ∈ D.ends i
  have hi : (P j).prob (fun q => D.blocks i j q a) ≤ ∑ v ∈ U, D.hit P j v := by
    simp_rw [hit_mean]
    rw [Law.prob,← Law.sum]
    refine Law.mono _ fun q => ?_
    have hn (v : V) (_ : v ∈ U) : 0 ≤ (if v ∈ D.sites j q then (1:ℝ) else 0) := by
      split <;> norm_num
    by_cases hh : D.blocks i j q a
    · obtain ⟨_,v,hv,ha,hg⟩ := hh
      refine le_trans ?_ (single_le_sum hn (show v ∈ U from mem_filter.mpr ⟨ha,hg⟩))
      simp only [ite_eq_left hv]
      split <;> norm_num
    simp only [hh,↓reduceIte]
    exact sum_nonneg hn
  refine hi.trans ?_
  unfold U
  rw [sum_filter]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : D.strong j v <;> by_cases hu : v ∈ D.ends i <;> simp [hv,hu,D.hit_nn]

omit [DecidableEq I] in
theorem outside_bound (j : I) :
    (∑ i, pair P D.blocks i j) ≤ (P j).mean fun q => ∑ v ∈ D.sites j q, D.total P v := by
  unfold pair
  rw [← Law.sum]
  exact Law.mono _ fun q =>
    (sum_le_sum fun i _ => D.single_bound P i j q).trans_eq sum_comm

omit [DecidableEq I] in
theorem target_bound (i : I) :
    (∑ j, pair P D.blocks i j) ≤ (P i).mean fun a =>
      (∑ v ∈ D.sites i a, D.strongTotal P v) +
        ∑ v ∈ D.sites i a, if v ∈ D.ends i then D.total P v else 0 := by
  simp_rw [pair_reverse]
  rw [← Law.sum]
  refine Law.mono _ fun a => (sum_le_sum fun j _ => D.reverse_bound P i j a).trans_eq ?_
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_add_distrib, strongTotal,sum_filter]
  by_cases h : v ∈ D.ends i <;> simp [h,total]

end Lists

end LinearCycles.ListChoice
end
