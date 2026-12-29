module

public import LinearCycles.PairCost

/-! Separate proposals on which at least one visit is strong from pairs of visits in the end set. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {x : Proposals Ω} {P : Law (Proposals Ω)}
    {Λ : ∀ i, Law (Option (Ω i))} {i : I} {q : Item Ω} {v : V}
    {B C : V → ℝ} {θ u : ℝ} {A : Type} {E : Finset A} {R U : Retained V}
variable [Fintype V]
variable {K K' : V → V → ℝ} {F G : ∀ i, Option (Ω i) → V → ℝ}

def jointLoad (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) (v z : V) :=
  ∑ i, (Λ i).prob (D.eitherStrong v z i)

def offeredFlag (D : Lists I V Ω) (i : I) (a : Option (Ω i)) (v : V) := D.seen v i a

def endFlag (D : Lists I V Ω) (i : I) (a : Option (Ω i)) (v : V) :=
  if v ∈ D.ends i then D.seen v i a else 0

def endValue (D : Lists I V Ω) (B : V → ℝ) (i : I) (a : Option (Ω i)) :=
  ∑ v ∈ (D.offered i a).filter (· ∈ D.ends i), B v

def endCommon (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) (B C : V → ℝ) :=
  ∑ i, (Λ i).mean (fun a => D.endValue B i a * D.endValue C i a)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem endValue_eq (D : Lists I V Ω) (B : V → ℝ) (i : I) (a : Option (Ω i)) :
    (∑ v, B v * D.endFlag i a v) = D.endValue B i a := by
  simp only [endFlag,seen,endValue,mul_ite,mul_one,mul_zero,← sum_filter,
    filter_mem_eq_inter,univ_inter]
  rw [inter_comm]

omit [DecidableEq I]

omit [Fintype V] in
theorem joint_le (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) (v z : V) :
    D.jointLoad Λ v z ≤ pairKernel Λ D.offeredFlag D.offeredFlag v z := by
  refine sum_le_sum fun i _ => Law.mono _ fun a => ?_
  by_cases he : D.eitherStrong v z i a
  · simp [he,offeredFlag,seen,he.1,he.2.1]
  simp only [he,↓reduceIte]
  exact mul_nonneg (D.seen_nn _ _ _) (D.seen_nn _ _ _)

omit [Fintype V] in
theorem kernel_le (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) (v z : V) :
    pairKernel Λ D.offeredFlag D.offeredFlag v z ≤
      D.jointLoad Λ v z + pairKernel Λ D.endFlag D.endFlag v z := by
  unfold pairKernel jointLoad
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Law.prob,← Law.plus]
  refine Law.mono _ fun a => ?_
  by_cases ev : v ∈ D.offered i a
  · by_cases ez : z ∈ D.offered i a
    · by_cases h : D.strong i v ∨ D.strong i z
      · simp only [offeredFlag,endFlag,seen,eitherStrong,ev,ez,h,and_self,↓reduceIte]
        split_ifs <;> norm_num
      have hv : v ∈ D.ends i := Classical.byContradiction fun h' => h (Or.inl (D.covers i v h'))
      have hz : z ∈ D.ends i := Classical.byContradiction fun h' => h (Or.inr (D.covers i z h'))
      simp [offeredFlag,endFlag,seen,eitherStrong,ev,ez,h,hv,hz]
    simp [offeredFlag,endFlag,seen,eitherStrong,ez]
  simp [offeredFlag,endFlag,seen,eitherStrong,ev]

theorem pairCost_offered (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) (B C : V → ℝ) :
    pairCost (pairKernel Λ D.offeredFlag D.offeredFlag) B C = D.commonImpact Λ B C := by
  rw [pairCost_kernel]
  simp only [offeredFlag,offerValue,seen,mul_ite,mul_one,mul_zero,← sum_filter,
    filter_mem_eq_inter,univ_inter,commonImpact]

theorem pairCost_joint (hb : ∀ v, 0 ≤ B v) (hc : ∀ v, 0 ≤ C v)
    (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) :
    pairCost (D.jointLoad Λ) B C ≤ D.commonImpact Λ B C :=
  (pairCost_mono hb hc (D.joint_le Λ)).trans_eq (D.pairCost_offered Λ B C)

theorem common_split (hb : ∀ v, 0 ≤ B v) (hc : ∀ v, 0 ≤ C v)
    (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) :
    D.commonImpact Λ B C ≤ pairCost (D.jointLoad Λ) B C + D.endCommon Λ B C := by
  rw [← D.pairCost_offered]
  refine (pairCost_mono hb hc (D.kernel_le Λ)).trans_eq ?_
  rw [pairCost_add,pairCost_kernel]
  simp only [endValue_eq,endCommon]

end Lists

end LinearCycles.ListChoice
end
