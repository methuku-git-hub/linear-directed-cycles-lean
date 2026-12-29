module

public import LinearCycles.SupportChoice

/-! The local lemma in terms of the probability sum through a single coordinate. Only outcomes of positive mass are required to satisfy the dependence conditions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

open DirectedCycles

theorem choose_by_incidence {E : Type} [Fintype E] (P : ∀ i, Law (Ω i))
    (A : E → (∀ i, Ω i) → Prop) (S : E → Finset I) (p : E → ℝ)
    (hs : ∀ e, ReadsOn P (S e) (A e))
    (hp : ∀ e, (independent P).prob (A e) ≤ p e)
    (hne : ∀ e, (S e).Nonempty) (hsize : ∀ e, (S e).card ≤ k)
    (ht : ∀ i, ∑ e with i ∈ S e, p e ≤ r) (hr : 0 ≤ r) (hm : k * r ≤ 1/48) :
    ∃ x, (independent P).mass x ≠ 0 ∧ ∀ e, ¬ A e x := by
  let J := fun i => univ.filter fun e => i ∈ S e
  let N := fun e => (S e).biUnion J
  have hn (e : E) : 0 ≤ p e := ((independent P).prob_range _).1.trans (hp e)
  have hsum (e : E) : ∑ j ∈ N e, p j ≤ 1/48 := by
    refine (Tour.sum_charge (S e) J p hn).trans ?_
    refine (sum_le_sum fun i _ => ht i).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsize e)) hr).trans hm
  have hsmall (e : E) : p e ≤ 1/48 := by
    obtain ⟨i,hi⟩ := hne e
    have h : e ∈ N e := mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    exact (single_le_sum (f := p) (fun e _ => hn e) h).trans (hsum e)
  obtain ⟨hx,hh⟩ := local_lemma_weight_condition p N hn hsmall
    (fun e => (hsum e).trans (by norm_num))
  have hdep (e f : E) (_ : f ≠ e) (h : f ∉ N e) : Disjoint (S e) (S f) :=
    disjoint_left.mpr fun i he hf => h (mem_biUnion.mpr ⟨i,he,mem_filter.mpr ⟨mem_univ _,hf⟩⟩)
  obtain ⟨x,hx'⟩ := local_choice P (fun e x => A e (project P x)) S N
    (fun e _ _ he => hs e _ _ (project_mass P _) (project_mass P _) (project_agree P he))
    hdep (fun e => 2*p e) (fun e => (hx e).1) (fun e => (hx e).2)
    (fun e => (project_prob P (A e)).trans_le ((hp e).trans (hh e)))
  exact ⟨project P x,project_mass P x,hx'⟩

end LinearCycles.ListChoice
end
