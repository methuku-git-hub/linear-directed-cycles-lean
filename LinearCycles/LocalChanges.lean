module

public import LinearCycles.CostTails

/-! Two locality principles. A positive column cost in a minimizing cut needs a retained row. A coordinate with zero change can be excluded from the dependency set. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

namespace Capacity
variable {R C : Type} [Fintype R] [Fintype C] {D : Capacity R C} {k : Cut R C}

theorem Minimizes.used_bound (hk : D.Minimizes k) (c : C) : D.altCol k c ≤ D.used k c := by
  let t : Cut R C := ⟨k.rows,insert c k.cols⟩
  have hu := hk t
  rw [along_columns,along_columns D t] at hu
  have he : (∑ j, D.altCol k j) ≤ ∑ j, D.altCol t j := le_of_add_le_add_left hu
  have hh (j) (hj : j ≠ c) : D.altCol k j = D.altCol t j := by
    simp [altCol,used,t,hj]
  have ht : D.altCol t c = D.used k c := by simp [altCol,t,used]
  exact (le_at c he hh).trans_eq ht

theorem Minimizes.touched (hk : D.Minimizes k) {c : C} (hc : 0 < D.altCol k c) :
    ∃ r ∈ k.rows, D.link r c ≠ 0 :=
  exists_ne_zero_of_sum_ne_zero (hc.trans_le (hk.used_bound c)).ne'

end Capacity

namespace Lists
variable {I : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
    {A : Proposals Ω → ℝ} {f : (i : I) → Option (Ω i) → ℝ} {U : Finset I}

theorem FromRest.reads (ha : FromRest A f) (P : ∀ i, Law (Option (Ω i)))
    (hu : ∀ j o, f j o ≠ 0 → j ∈ U) : DependsOn P U A := by
  intro x y _ _ he
  have aux (S : Finset I) (hs : ∀ j ∈ S, j ∉ U)
      (z : Proposals Ω) (hz : ∀ j ∉ S, z j = y j) : A z = A y := by
    induction S using Finset.induction_on generalizing z with
    | empty =>
      exact congrArg A (funext fun j => hz j (notMem_empty _))
    | @insert j S _ ih =>
      have h₀ (o : Option (Ω j)) : f j o = 0 :=
        Classical.byContradiction fun hn => hs j (mem_insert_self _ _) (hu j o hn)
      have hh := ha.oscillates j z (z j) (y j)
      rw [Function.update_eq_self,h₀,h₀,add_zero] at hh
      refine (sub_eq_zero.mp (abs_nonpos_iff.mp hh)).trans
        (ih (fun i hi => hs i (mem_insert_of_mem hi)) _ ?_)
      intro i hi
      by_cases h : i = j
      · subst i
        exact Function.update_self _ _ _
      rw [Function.update_of_ne h]
      exact hz i (by simp [hi,h])
  exact aux (univ \ U) (fun _ hj => (mem_sdiff.mp hj).2) x
    (fun j hj => he j (by simpa using hj))

end Lists

end LinearCycles.ListChoice
end
