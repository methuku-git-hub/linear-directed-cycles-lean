module

public import LinearCycles.ListInteraction

/-! Use the end-column bound on one side and the number of end visits in a proposal on the other. -/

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
variable {N : ℕ}

def endLoad (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) (v : V) :=
  ∑ i, if v ∈ D.ends i then (Λ i).prob (fun a => v ∈ D.offered i a) else 0

omit [DecidableEq I]
section
omit [Fintype I] [∀ i, Fintype (Ω i)] [Fintype V]

theorem endValue_nn (hb : ∀ v, 0 ≤ B v) (D : Lists I V Ω) (i : I) (a : Option (Ω i)) :
    0 ≤ D.endValue B i a := sum_nonneg fun _ _ => hb _

theorem endValue_bound (hs : D.Short N) (hb : ∀ v, B v ≤ u) (hu : 0 ≤ u)
    (i : I) (a : Option (Ω i)) : D.endValue B i a ≤ endCount N * u := by
  cases a with
  | none => simp [endValue,offered,endCount]; positivity
  | some a =>
    refine (sum_le_sum fun v _ => hb v).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hs.ends i i a) hu

theorem endValue_witness {a : Option (Ω i)} (he : D.endValue B i a ≠ 0) :
    ∃ v ∈ D.ends i, B v ≠ 0 := by
  obtain ⟨v,hv,hb⟩ := exists_ne_zero_of_sum_ne_zero he
  exact ⟨v,(mem_filter.mp hv).2,hb⟩

end

theorem endValue_mean (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) (B : V → ℝ) :
    (∑ i, (Λ i).mean (D.endValue B i)) = ∑ v, B v * D.endLoad Λ v := by
  simp only [endLoad,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun i _ => ?_
  have he : D.endValue B i = fun a => ∑ v, B v * D.endFlag i a v :=
    funext fun a => (D.endValue_eq B i a).symm
  rw [he,Law.sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Law.scale]
  by_cases hv : v ∈ D.ends i <;> simp only [endFlag,hv,↓reduceIte,Law.mean_const,seen,Law.prob]
  congr 1
  refine (Λ i).congr fun a _ => ?_
  by_cases ha : v ∈ D.offered i a <;> simp [ha]

theorem endCommon_le (hs : D.Short N) (hb : ∀ v, B v ≤ u) (hu : 0 ≤ u)
    (hc : ∀ v, 0 ≤ C v) (hl : ∀ v, D.endLoad Λ v ≤ θ) :
    D.endCommon Λ B C ≤ endCount N * u * (θ * ∑ z, C z) := by
  refine le_trans (b := endCount N * u * ∑ i, (Λ i).mean (D.endValue C i)) ?_ ?_
  · rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← Law.scale]
    exact Law.mono _ fun a => mul_le_mul_of_nonneg_right (endValue_bound hs hb hu _ _)
      (endValue_nn hc D _ _)
  rw [D.endValue_mean]
  apply mul_le_mul_of_nonneg_left _ (by unfold endCount; positivity)
  rw [Finset.mul_sum]
  exact sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left (hl z) (hc z)).trans_eq (mul_comm _ _)

omit [Fintype V] in
theorem endCommon_zero (Λ : ∀ i, Law (Option (Ω i)))
    (hh : ∀ i v z, v ∈ D.ends i → z ∈ D.ends i → B v ≠ 0 → C z ≠ 0 → False) :
    D.endCommon Λ B C = 0 := by
  refine sum_eq_zero fun i _ => ?_
  refine Eq.trans ((Λ i).congr (g := fun _ => 0) fun a _ => ?_) ((Λ i).mean_const _)
  by_cases hb : D.endValue B i a = 0
  · rw [hb,zero_mul]
  refine mul_eq_zero_of_right _ (Classical.byContradiction fun hc => ?_)
  obtain ⟨v,hv,hb'⟩ := endValue_witness hb
  obtain ⟨z,hz,hc'⟩ := endValue_witness hc
  exact hh i v z hv hz hb' hc'

end Lists

end LinearCycles.ListChoice
end
