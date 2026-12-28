module

public import LinearCycles.Balance
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! One pass of cycle-joining interchanges. An integer-valued function
invariant under a permutation is constant on each of its orbits. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type} [Fintype E]

def Stable (π : Perm E) (f : E → ℤ) := ∀ i, f (π i) = f i

theorem interchange (π : Perm E) (x y : E) :
    ∃ σ : Perm E, (∀ i, σ i = π i ∨ (π i = x ∧ σ i = y) ∨ (π i = y ∧ σ i = x)) ∧
      ∀ f, Stable σ f → Stable π f ∧ f x = f y := by
  by_cases h : ∀ f, Stable π f → f x = f y
  · exact ⟨π,fun i => Or.inl rfl,fun f hf => ⟨hf,h f hf⟩⟩
  push Not at h
  obtain ⟨g,hg,hne⟩ := h
  let σ := swap x y * π
  refine ⟨σ,?_,?_⟩
  · intro i
    by_cases e : π i = x
    · exact Or.inr (Or.inl ⟨e,by simp [σ,e]⟩)
    by_cases e' : π i = y
    · exact Or.inr (Or.inr ⟨e',by simp [σ,e']⟩)
    exact Or.inl (swap_apply_of_ne_of_ne e e')
  intro f hf
  let S := univ.filter (fun i => g i = g x)
  have hx : x ∈ S := by simp [S]
  have he : ∑ i ∈ S, f i = ∑ i ∈ S, f (swap x y i) := by
    exact sum_equiv π (fun i => by simp [S,hg i]) (fun i _ => (hf i).symm)
  have hd : ∑ i ∈ S, (f i - f (swap x y i)) = 0 := by rw [sum_sub_distrib,he,sub_self]
  rw [sum_eq_single_of_mem x hx (by
    intro j hj hjx
    have hjy : j ≠ y := by
      rintro rfl
      exact hne (mem_filter.mp hj).2.symm
    rw [swap_apply_of_ne_of_ne hjx hjy,sub_self]),swap_apply_left,sub_eq_zero] at hd
  refine ⟨?_,hd⟩
  intro i
  rw [← hf i,show σ i = swap x y (π i) from rfl]
  by_cases e : π i = x
  · rw [e,swap_apply_left,hd]
  by_cases e' : π i = y
  · rw [e',swap_apply_right,hd]
  rw [swap_apply_of_ne_of_ne e e']

def Occupies (p : E × E) (x : E) := x = p.1 ∨ x = p.2

def Separate (M : Finset (E × E)) :=
  ∀ p ∈ M, ∀ q ∈ M, ∀ x, Occupies p x → Occupies q x → p = q

def Moves (M : Finset (E × E)) (i j : E) :=
  j = i ∨ ∃ p ∈ M, Occupies p i ∧ Occupies p j

theorem pass (M : Finset (E × E)) (hm : Separate M) (π : Perm E) :
    ∃ σ : Perm E, (∀ i, Moves M (π i) (σ i)) ∧
      ∀ f, Stable σ f → Stable π f ∧ ∀ p ∈ M, f p.1 = f p.2 := by
  induction M using Finset.induction_on with
  | empty => exact ⟨π,fun _ => Or.inl rfl,fun _ hf => ⟨hf,by simp⟩⟩
  | @insert p M hp ih =>
    obtain ⟨σ,hs,hf⟩ := ih (fun q hq r hr => hm q (mem_insert_of_mem hq) r (mem_insert_of_mem hr))
    obtain ⟨τ,ht,hu⟩ := interchange σ p.1 p.2
    refine ⟨τ,?_,?_⟩
    · intro i
      have aux (hi : Occupies p (σ i)) (he : Occupies p (τ i)) :
          Moves (insert p M) (π i) (τ i) := by
        rcases hs i with h|⟨q,hq,_,h'⟩
        · exact Or.inr ⟨p,mem_insert_self _ _,h ▸ hi,he⟩
        have heq := hm p (mem_insert_self _ _) q (mem_insert_of_mem hq) _ hi h'
        exact (hp (heq.symm ▸ hq)).elim
      rcases ht i with h|⟨e,e'⟩|⟨e,e'⟩
      · rw [h]
        exact (hs i).imp_right fun ⟨q,hq,he⟩ => ⟨q,mem_insert_of_mem hq,he⟩
      · exact aux (Or.inl e) (Or.inr e')
      exact aux (Or.inr e) (Or.inl e')
    intro f ht'
    obtain ⟨h,h'⟩ := hu f ht'
    obtain ⟨h₁,h₂⟩ := hf f h
    exact ⟨h₁,by simpa using And.intro h' h₂⟩

end LinearCycles.Tour
end
