module

public import LinearCycles.RuleSum

/-! Delete the saturated sources of a maximal allocation. Every further subset of the surviving sources satisfies all capacity constraints. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable {ι : Type} {Ω : ι → Type} {x : ∀ i, Ω i} {A : Finset J}
  {read : Finset J → Finset ι} {r₀ : ℕ}
namespace Rules
variable (D E : Rules J Ω)

private theorem keep (a : D.Id → ℝ) (x : ∀ i, Ω i)
    (h : ∀ k ∈ A, through D.uses a k < 1) (j : J) :
    D.spent x A j ≤
      ∑ i with j ∈ D.uses i ∧ (∀ k ∈ D.uses i, through D.uses a k < 1), D.fee i x := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => D.nn _ _)
  intro i hi
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,h₁,fun k hk => h k (h₂ hk)⟩

variable [Fintype J]

def survivors (a : D.Id → ℝ) := univ.filter fun j => through D.uses a j < 1

theorem survivors_iff (a : D.Id → ℝ) (j : J) :
    j ∈ D.survivors a ↔ through D.uses a j < 1 := by simp [survivors]

theorem remove (x : ∀ i, Ω i) :
    ∃ a, Feasible D.uses (fun i => D.fee i x) a ∧ D.obeys x (D.survivors a) := by
  obtain ⟨a,h,h'⟩ := delete D.uses (fun i => D.fee i x) (fun i => D.nn i x)
  refine ⟨a,h,fun j hj => le_trans ?_ (h' j ((D.survivors_iff a j).mp hj)).le⟩
  exact D.keep a x (fun k hk => (D.survivors_iff a k).mp hk) j

omit [Fintype J] in
theorem restrict {B : Finset J} (h : D.obeys x A) (hs : B ⊆ A) : D.obeys x B := by
  intro j hj
  refine le_trans ?_ (h j (hs hj))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => D.nn _ _)
  intro i hi
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,h₁,h₂.trans hs⟩

end Rules

end LinearCycles.Allocation
end
