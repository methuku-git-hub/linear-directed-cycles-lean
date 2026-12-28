module

public import DirectedCycles.Basic
public import Mathlib.Combinatorics.Hall.Finite

/-! Exact balancing by Hall's theorem. Each optional arc may match to itself.
After deleting unused fixed points, the matching is a permutation of the
retained arcs that sends arrivals to exits. Parallel arcs and loops are allowed. -/

@[expose] public section
namespace LinearCycles.Tour
open Finset
open scoped Classical

variable {V E : Type} [Fintype E] (src dst : E → V) (required : E → Prop)

def CutCondition : Prop :=
  ∀ U : Finset V,
    (univ.filter fun e => dst e ∈ U ∧ src e ∉ U ∧ required e).card ≤
      (univ.filter fun e => src e ∈ U ∧ dst e ∉ U).card

theorem balance_matching (h : CutCondition src dst required) :
    ∃ π : Equiv.Perm E, ∀ i, src (π i) = dst i ∨ (π i = i ∧ ¬required i) := by
  let N := fun i => univ.filter fun j => src j = dst i ∨ (j = i ∧ ¬required i)
  have hh (s : Finset E) : s.card ≤ (s.biUnion N).card := by
    let U := s.image dst
    let A := s.filter fun e => src e ∉ U ∧ required e
    let F := univ.filter fun e => src e ∈ U ∧ dst e ∉ U
    have ha : A.card ≤ F.card := by
      refine le_trans (card_le_card ?_) (h U)
      intro i hi
      obtain ⟨hi,h'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,mem_image_of_mem dst hi,h'⟩
    have hf : F ⊆ s.biUnion N := by
      intro e he
      obtain ⟨i,hi,hie⟩ := mem_image.mp (mem_filter.mp he).2.1
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,Or.inl hie.symm⟩⟩
    have hs : s \ A ⊆ s.biUnion N := by
      intro e he
      obtain ⟨he,ha⟩ := mem_sdiff.mp he
      by_cases hu : src e ∈ U
      · obtain ⟨i,hi,hie⟩ := mem_image.mp hu
        exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,Or.inl hie.symm⟩⟩
      have hn : ¬required e := fun hr => ha (mem_filter.mpr ⟨he,hu,hr⟩)
      exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨rfl,hn⟩⟩⟩
    have hd : Disjoint (s \ A) F := disjoint_left.mpr fun i hi he =>
      (mem_filter.mp he).2.2 (mem_image_of_mem dst (mem_sdiff.mp hi).1)
    have hu := card_le_card (union_subset hs hf)
    rw [card_union_of_disjoint hd,card_sdiff_of_subset (show A ⊆ s from filter_subset _ _)] at hu
    omega
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hh
  exact ⟨Equiv.ofBijective f hf.bijective_of_finite,fun i => (mem_filter.mp (hm i)).2⟩

theorem exact_balance (h : CutCondition src dst required) :
    ∃ S : Finset E, (∀ i, required i → i ∈ S) ∧
      (∀ v, (S.filter fun i => src i = v).card = (S.filter fun i => dst i = v).card) ∧
      ∃ π : Equiv.Perm S, ∀ i : S, src (π i) = dst i := by
  obtain ⟨π,hπ⟩ := balance_matching src dst required h
  let S := univ.filter fun i => required i ∨ π i ≠ i
  have he (i : E) : i ∈ S ↔ π i ∈ S := by
    by_cases h : π i = i
    · rw [h]
    simp only [S,mem_filter,mem_univ,true_and,Ne,π.injective.eq_iff,h,not_false_eq_true,or_true]
  have hj (i : E) (hi : i ∈ S) : src (π i) = dst i := by
    rcases hπ i with e | ⟨e,hn⟩
    · exact e
    exact ((mem_filter.mp hi).2.elim hn (fun h => h e)).elim
  refine ⟨S,fun i hi => mem_filter.mpr ⟨mem_univ _,Or.inl hi⟩,?_,
    π.subtypeEquiv he,fun i => hj i i.property⟩
  intro v
  symm
  refine card_equiv π ?_
  intro i
  simp only [mem_filter,← he]
  exact and_congr_right fun h' => by rw [hj i h']

end LinearCycles.Tour
