module

public import LinearCycles.BlockingScale

/-! The final selection uses sets of unreserved sites, with family-specific end sites and strong sites. At a common site at least one of the two lists is blocked. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

structure Lists (I V : Type) (Ω : I → Type) where
  sites : ∀ i, Ω i → Finset V
  ends : I → Finset V
  strong : I → V → Prop
  covers : ∀ i v, v ∉ ends i → strong i v

namespace Lists
variable (D : Lists I V Ω) (P : ∀ i, Law (Ω i)) {i j : I} {v : V}
    {q : Ω j} {a : Ω i}

def blocks (i j : I) (q : Ω j) (a : Ω i) :=
  i ≠ j ∧ ∃ v ∈ D.sites j q, v ∈ D.sites i a ∧ (D.strong j v ∨ v ∈ D.ends i)

def hit (i : I) (v : V) := (P i).prob fun a => v ∈ D.sites i a
def total (v : V) := ∑ i, D.hit P i v
def strongTotal (v : V) := ∑ i with D.strong i v, D.hit P i v

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem self_clear (i : I) (q a : Ω i) : ¬ D.blocks i i q a := fun h => h.1 rfl

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem separate (hij : i ≠ j) (h : ¬ D.blocks i j q a) (g : ¬ D.blocks j i a q) :
    Disjoint (D.sites i a) (D.sites j q) := by
  refine disjoint_left.mpr fun v ha hq => ?_
  by_cases he : v ∈ D.ends i
  · exact h ⟨hij,v,hq,ha,.inr he⟩
  exact g ⟨hij.symm,v,ha,hq,.inl (D.covers _ _ he)⟩

omit [Fintype I] [DecidableEq I] in
theorem hit_nn (i : I) (v : V) : 0 ≤ D.hit P i v := ((P i).prob_range _).1

omit [Fintype I] [DecidableEq I] in
theorem hit_mean (i : I) (v : V) :
    D.hit P i v = (P i).mean fun a => if v ∈ D.sites i a then 1 else 0 := by
  refine Law.congr _ fun a _ => ?_
  by_cases h : v ∈ D.sites i a <;> simp [h]

omit [Fintype I] [DecidableEq I] in
theorem single_bound (i j : I) (q : Ω j) :
    single P D.blocks i j q ≤ ∑ v ∈ D.sites j q, D.hit P i v := by
  unfold single Law.prob
  simp_rw [hit_mean]
  rw [← Law.sum]
  refine Law.mono _ fun a => ?_
  have hn (v : V) (_ : v ∈ D.sites j q) : 0 ≤ (if v ∈ D.sites i a then (1:ℝ) else 0) := by
    split <;> norm_num
  split
  next hh =>
    obtain ⟨_,v,hv,ha,_⟩ := hh
    exact (ite_eq_left ha).symm.trans_le (single_le_sum hn hv)
  exact sum_nonneg hn

omit [Fintype I] [DecidableEq I] in
theorem hit_sum [Fintype V] (i : I) :
    ∑ v, D.hit P i v = (P i).mean (fun a => ((D.sites i a).card:ℝ)) := by
  simp_rw [hit_mean]
  rw [← Law.sum]
  exact Law.congr _ fun a _ => by
    rw [← sum_filter,show univ.filter (· ∈ D.sites i a) = D.sites i a by ext; simp]
    simp

end Lists

end LinearCycles.ListChoice
end
