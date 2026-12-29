module

public import LinearCycles.Allocate

/-! Ordered tuples of objects with disjoint source sets. Ordering will cost one factor of the tuple length in the incidence bound. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

def footprint (t : Fin n → I) := univ.biUnion fun j => U (t j)

def separated : {n : ℕ} → (Fin n → I) → Prop
  | 0, _ => True
  | _n+1, t => Disjoint (U (t 0)) (footprint U (Fin.tail t)) ∧ separated (Fin.tail t)

def prepend (i : I) (t : Fin n → I) : Fin (n+1) → I := Fin.cons i t

theorem tuple_sum [Fintype I] (F : (Fin (n+1) → I) → ℝ) :
    (∑ t, F t) = ∑ i, ∑ t, F (prepend i t) := by
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => I),Fintype.sum_prod_type]
  rfl

theorem at_tuple (t : Fin n → I) (j : J) :
    j ∈ footprint U t ↔ ∃ a, j ∈ U (t a) := by simp [footprint]

theorem tuple_size (hu : ∀ i, (U i).card ≤ k) (t : Fin n → I) :
    (footprint U t).card ≤ n*k := by
  refine card_biUnion_le.trans ((sum_le_sum fun i _ => hu (t i)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem prepend_foot (i : I) (t : Fin n → I) :
    footprint U (prepend i t) = U i ∪ footprint U t := by
  ext j
  simp only [at_tuple,mem_union,Fin.exists_fin_succ,prepend,Fin.cons_zero,Fin.cons_succ]

theorem prepend_sep (i : I) (t : Fin n → I) :
    separated U (prepend i t) ↔ Disjoint (U i) (footprint U t) ∧ separated U t := by
  simp [separated,prepend]

theorem footprint_subset (t : Fin n → I) (A : Finset J) :
    footprint U t ⊆ A ↔ ∀ i, U (t i) ⊆ A := by
  simp [footprint,biUnion_subset_iff_forall_subset]

theorem disjoint_tuple (A : Finset J) (t : Fin n → I) :
    Disjoint A (footprint U t) ↔ ∀ a, Disjoint A (U (t a)) := by
  simp [footprint,disjoint_biUnion_right]

theorem dominated (S : I → Finset V)
    (hs : ∀ i j, Disjoint (U i) (U j) → Disjoint (S i) (S j))
    (t : Fin n → I) (u : Fin k → I) (h : Disjoint (footprint U t) (footprint U u)) :
    Disjoint (footprint S t) (footprint S u) := by
  rw [disjoint_tuple]
  intro i
  rw [disjoint_comm,disjoint_tuple]
  intro j
  exact hs _ _ ((disjoint_tuple U _ t).mp ((disjoint_tuple U _ u).mp h i).symm j)

end LinearCycles.Allocation
end
