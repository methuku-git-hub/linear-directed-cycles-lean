module

public import LinearCycles.SimplexMesh

/-! A continuous family of costs with a pointwise bound on the
weighted average has a common point below any larger threshold. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Subdivision
open Finset
open scoped Classical

variable {A I : Type}

variable [Fintype I] {x : I → ℝ} {a b : ℝ}

theorem domain_compact : IsCompact (domain I) := by
  have he : domain I = (⋂ i : I, {x : I → ℝ | 0 ≤ x i}) ∩
      {x : I → ℝ | ∑ i, x i = 1} := by
    ext; simp [domain]
  have hc : IsClosed (domain I) := by
    rw [he]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  refine (isCompact_Icc : IsCompact (Set.Icc (0 : I → ℝ) 1)).of_isClosed_subset hc ?_
  intro x hx
  exact ⟨hx.1,fun i => (single_le_sum (f := x) (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2⟩

theorem support_cost (hx : x ∈ domain I) (F : I → ℝ)
    (ha : ∑ i, x i * F i ≤ a) : ∃ i, 0 < x i ∧ F i ≤ a := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < x i := by
    by_contra! h
    have hz := sum_eq_zero (s := univ) (f := x) fun i _ => le_antisymm (h i) (hx.1 i)
    exact zero_ne_one (hz.symm.trans hx.2)
  by_contra! hh
  have he : (∑ j, x j * a) < ∑ j, x j * F j := by
    refine sum_lt_sum ?_ ?_
    case refine_2 => exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (hh i hi) hi⟩
    intro j _
    rcases (hx.1 j).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hh j e).le e.le
  rw [← sum_mul,hx.2,one_mul] at he
  exact (not_lt.mpr ha) he

theorem common_point [Nonempty I] (F : (I → ℝ) → I → ℝ)
    (hc : ContinuousOn F (domain I)) (h : ∀ x ∈ domain I, ∑ i, x i * F x i ≤ a)
    (hab : a < b) : ∃ x ∈ domain I, ∀ i, F x i < b := by
  have he (x : I → ℝ) : ∃ i, x ∈ domain I → 0 < x i ∧ F x i ≤ a := by
    by_cases hx : x ∈ domain I
    · obtain ⟨i,hi⟩ := support_cost hx _ (h x hx)
      exact ⟨i,fun _ => hi⟩
    exact ⟨Classical.arbitrary I,fun h => False.elim (hx h)⟩
  choose c hh using he
  obtain ⟨ε,hε,hs⟩ := Metric.uniformContinuousOn_iff.mp
    (domain_compact.uniformContinuousOn_of_continuous hc) (b-a) (by linarith)
  obtain ⟨x,hx,ht⟩ := close_labels c (fun x hx => (hh x hx).1) hε
  refine ⟨x,hx,?_⟩
  intro i
  obtain ⟨y,hy,hd,rfl⟩ := ht i
  have hf := (dist_le_pi_dist (F x) (F y) (c y)).trans_lt (hs x hx y hy hd)
  rw [Real.dist_eq] at hf
  linarith [(hh y hy).2,(abs_lt.mp hf).2]

end LinearCycles.Subdivision
end
