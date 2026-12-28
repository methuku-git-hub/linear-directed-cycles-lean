module

public import LinearCycles.FinalTag

/-! The tax sum and the spacing screen examine only internal boundaries. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A T : Type} {x : List (A × T)} {i j : ℕ}
    {U : Type} {f : List (A × T) → U}

theorem free_tax (tag : A × T → ℕ) : FreeTag (taxSum tag) := by
  intro x a t u
  simp only [taxSum,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i hi
  unfold atTag
  rw [part_same x a t u (mem_range.mp hi : i+1 ≤ x.length)]

theorem free_violation (B : Finset ℕ) (tag : A × T → ℕ) (x : List (A × T)) (a : A) (t u : T) :
    Violation B tag (x++[(a,t)]) → Violation B tag (x++[(a,u)]) := by
  simp only [Violation,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel]
  rintro ⟨H,hH,S,hS,h₀,h₁,he⟩
  refine ⟨H,hH,S,hS,h₀,h₁,Eq.trans ?_ he⟩
  refine prod_congr rfl fun i hi => ?_
  have hh := mem_range.mp ((mem_powersetCard.mp hS).1 hi)
  rw [part_same x a u t (by omega : i-0+1 ≤ x.length)]

theorem free_spacing (B : Finset ℕ) (tag : A × T → ℕ) :
    FreeTag (spacing B tag) := by
  intro x a t u
  unfold spacing
  rw [show Violation B tag (x++[(a,t)]) ↔ Violation B tag (x++[(a,u)]) from
    ⟨free_violation B tag x a t u,free_violation B tag x a u t⟩]

end LinearCycles.Intervals
end
