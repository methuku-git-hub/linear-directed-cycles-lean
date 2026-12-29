module

public import LinearCycles.TupleSources

/-! Products on ordered tuples of pairwise disjoint sources sum to the recursive moment. Retain a fixed first object for a lower bound on incidence. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable [Fintype I] {A : Finset I} {i : I} {j : J} {t : Fin n → I}

def ticket (f : I → ℝ) (A : Finset I) (t : Fin n → I) : ℝ :=
  if separated U t ∧ ∀ j, t j ∈ A then ∏ j, f (t j) else 0

omit [Fintype I] in
theorem ticket_nn (hf : ∀ i, 0 ≤ f i) (A : Finset I) (t : Fin n → I) :
    0 ≤ ticket U f A t := by
  unfold ticket
  split
  · exact prod_nonneg (fun _ _ => hf _)
  exact le_rfl

omit [Fintype I] in
theorem prepend_ticket (f : I → ℝ) (A : Finset I) (i : I) (t : Fin n → I) :
    ticket U f A (prepend i t) =
      if i ∈ A then f i * ticket U f (rest U A i) t else 0 := by
  have he : (separated U (prepend i t) ∧ ∀ j, prepend i t j ∈ A) ↔
      i ∈ A ∧ separated U t ∧ ∀ j, t j ∈ rest U A i := by
    rw [prepend_sep,disjoint_tuple]
    simp only [Fin.forall_fin_succ,prepend,Fin.cons_zero,
      Fin.cons_succ,rest,mem_filter,forall_and]
    tauto
  simp only [ticket,he]
  simp only [Fin.prod_univ_succ,prepend,Fin.cons_zero,Fin.cons_succ,
    ite_and,mul_ite,mul_zero]

theorem ticket_total (f : I → ℝ) (A : Finset I) (n : ℕ) :
    ∑ t : Fin n → I, ticket U f A t = moment U f n A := by
  induction n generalizing A with
  | zero => simp [moment,ticket,separated]
  | succ n ih =>
    rw [tuple_sum,moment]
    simp only [prepend_ticket,← ite_sum_zero,← Finset.mul_sum,ih,← sum_filter,
      filter_mem_eq_inter,univ_inter]

def inside (S : Finset J) := univ.filter fun i => U i ⊆ S

theorem inside_ticket (S : Finset J) (f : I → ℝ) (t : Fin n → I) :
    ticket U f (inside U S) t =
      if footprint U t ⊆ S then ticket U f univ t else 0 := by
  simp only [ticket,footprint_subset,inside,mem_filter,mem_univ,true_and,implies_true,
    and_true,ite_and]
  by_cases h : separated U t <;> simp [h]

theorem ticket_through (hf : ∀ i, 0 ≤ f i) (hi : i ∈ A) (hj : j ∈ U i) (n : ℕ) :
    f i * moment U f n (rest U A i) ≤
      through (footprint U (n := n+1)) (ticket U f A) j := by
  rw [through,sum_filter,tuple_sum]
  have hn (k : I) (_ : k ∈ univ) :
      0 ≤ ∑ t : Fin n → I, if j ∈ footprint U (prepend k t) then ticket U f A (prepend k t) else 0 :=
    sum_nonneg fun _ _ => by split <;> first | exact ticket_nn U hf _ _ | exact le_rfl
  refine le_trans ?_ (single_le_sum hn (mem_univ i))
  simp only [prepend_foot,mem_union,hj,true_or,ite_true,prepend_ticket,hi,← Finset.mul_sum,ticket_total]
  exact le_rfl

end LinearCycles.Allocation
end
