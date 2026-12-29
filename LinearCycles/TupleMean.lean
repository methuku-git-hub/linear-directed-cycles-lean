module

public import LinearCycles.TupleUpper

/-! An object may use its own extra independent coordinates. Disjoint sources must imply disjoint coordinate sets. Under this hypothesis every tuple weight factors in expectation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i)) (S : I → Finset ι)
variable (g : I → (∀ i, Ω i) → ℝ)
  (hd : ∀ i, Depends (S i) (g i))
  (hi : ∀ i j, Disjoint (U i) (U j) → Disjoint (S i) (S j))

include hd

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem tuple_dep (t : Fin n → I) :
    Depends (footprint S t) (fun x => ∏ j, g (t j) x) := by
  intro x y he
  exact prod_congr rfl fun j _ => hd (t j) x y fun i hi' =>
    he i ((at_tuple S t i).mpr ⟨j,hi'⟩)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem ticket_dep (t : Fin n → I) (A : Finset I) :
    Depends (footprint S t) (fun x => ticket U (fun i => g i x) A t) := by
  intro x y he
  simp only [ticket]
  split
  · exact tuple_dep S g hd t x y he
  rfl

include hi
theorem tuple_mean (t : Fin n → I) (ht : separated U t) :
    (independent P).mean (fun x => ∏ j, g (t j) x) =
      ∏ j, (independent P).mean (g (t j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h,ht⟩ := (show Disjoint (U (t 0)) (footprint U (Fin.tail t)) ∧
        separated U (Fin.tail t) from ht)
    have hs : Disjoint (S (t 0)) (footprint S (Fin.tail t)) :=
      (disjoint_tuple S _ _).mpr fun j => hi _ _ ((disjoint_tuple U _ _).mp h j)
    simp only [Fin.prod_univ_succ]
    exact (independent_mul P _ (hd (t 0)) (tuple_dep S g hd (Fin.tail t)) hs).trans
      (congrArg ((independent P).mean (g (t 0)) * ·) (ih _ ht))

theorem ticket_mean (t : Fin n → I) (A : Finset I) :
    (independent P).mean (fun x => ticket U (fun i => g i x) A t) =
      ticket U (fun i => (independent P).mean (g i)) A t := by
  by_cases ht : separated U t ∧ ∀ j, t j ∈ A
  · simp only [ticket,ite_eq_left ht]
    exact tuple_mean U P S g hd hi _ ht.1
  simp only [ticket,ite_eq_right ht,mean_const]

end LinearCycles.Allocation
end
