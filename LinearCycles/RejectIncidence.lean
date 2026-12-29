module

public import LinearCycles.RejectTail

/-! Each forbidden proposal contributes once to its own incidence. Each pair is counted in both orders. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Rejection
variable (P : ∀ i, Law (Ω i)) (F : ∀ i, Ω i → Prop) (B : ∀ i, Ω i → Finset V)

def edge (e : I × I) (x : ∀ i, Ω i) :=
  if e.1 = e.2 then F e.1 (x e.1)
  else ¬ Disjoint (B e.1 (x e.1)) (B e.2 (x e.2))

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem two_local : TwoLocal (edge F B) := by
  intro e x y h
  simp only [edge,h e.1 (by simp [ends]),h e.2 (by simp [ends])]

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem swap (i j : I) : edge F B (j,i) = edge F B (i,j) := by
  by_cases h : i = j
  · rw [h]
  ext x
  simp [edge,h,Ne.symm h,disjoint_comm]

theorem pair_mean (i j : I) (h : i ≠ j) (f : Ω i → Ω j → ℝ) :
    (independent P).mean (fun x => f (x i) (x j)) =
      (P i).mean (fun a => (P j).mean (f a)) := by
  rw [← total_mean P {i},← coordinate_mean P i (fun a => (P j).mean (f a))]
  refine Law.congr _ fun x _ => ?_
  rw [restrict_mean _ _ j (by simp [h.symm])]
  · simp only [Function.update_self,Function.update_of_ne h]
  intro x y he
  dsimp only
  rw [he _ (mem_insert_self _ _),he _ (mem_insert_of_mem (mem_singleton_self i))]

theorem loop (i : I) :
    (independent P).prob (edge F B (i,i)) = (P i).prob (F i) := by
  simp only [Law.prob,edge,↓reduceIte]
  exact coordinate_mean P _ (Law.flag (F i))

theorem through_eq (f : I × I → ℝ) (i : I) :
    Allocation.through ends f i =
      (∑ j, f (i,j)) + ∑ j ∈ univ.erase i, f (j,i) := by
  rw [Allocation.through,sum_filter,Fintype.sum_prod_type]
  conv_lhs => rw [← add_sum_erase univ _ (mem_univ i)]
  congr 1
  · simp [ends]
  refine sum_congr rfl fun j hj => ?_
  simp [ends,Ne.symm (mem_erase.mp hj).1]

theorem count (i : I) :
    incidence P (edge F B) i = (P i).prob (F i) +
      2 * ∑ j ∈ univ.erase i, (independent P).prob (edge F B (i,j)) := by
  rw [incidence,through_eq,← add_sum_erase univ
    (fun j => (independent P).prob (edge F B (i,j))) (mem_univ i),loop,two_mul,add_assoc]
  congr 2
  exact sum_congr rfl fun j _ => by rw [swap F B i j]

end Rejection

end LinearCycles.ListChoice
end
