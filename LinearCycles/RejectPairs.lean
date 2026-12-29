module

public import LinearCycles.Deletion
public import LinearCycles.AcceptedLists

/-! A maximal matching with loops rejects every forbidden vertex and covers every conflicting pair. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Rejection
variable {E : I × I → Prop} {H : Finset (I × I)}

def ends (e : I × I) : Finset I := {e.1, e.2}

def covered (H : Finset (I × I)) := H.biUnion ends

def Matching (E : I × I → Prop) (H : Finset (I × I)) :=
  (∀ e ∈ H, E e) ∧ ∀ e ∈ H, ∀ d ∈ H, e ≠ d → Disjoint (ends e) (ends d)

def Covers (E : I × I → Prop) (H : Finset (I × I)) :=
  ∀ i j, E (i,j) → i ∈ covered H ∨ j ∈ covered H

theorem maximal (E : I × I → Prop) : ∃ H, Matching E H ∧ Covers E H := by
  let P := univ.powerset.filter (Matching E)
  have hn : P.Nonempty := ⟨∅,by simp [P,Matching]⟩
  obtain ⟨H,ha,hmax⟩ := exists_max_image P Finset.card hn
  have hv := (mem_filter.mp ha).2
  refine ⟨H,hv,fun i j he => ?_⟩
  by_contra! h
  have hn' : (i,j) ∉ H := fun hh => h.1 (mem_biUnion.mpr ⟨_,hh,by simp [ends]⟩)
  have hd (d) (hd : d ∈ H) : Disjoint (ends (i,j)) (ends d) := by
    refine disjoint_left.mpr fun k hk hk' => ?_
    have hc : k ∈ covered H := mem_biUnion.mpr ⟨_,hd,hk'⟩
    simp only [ends,mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact h.1 hc
    · exact h.2 hc
  have hp : insert (i,j) H ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_,?_⟩
    · intro e h'
      rcases mem_insert.mp h' with rfl | h'
      · exact he
      · exact hv.1 _ h'
    intro e h' d h'' hne
    rcases mem_insert.mp h' with rfl | h' <;> rcases mem_insert.mp h'' with rfl | h''
    · exact (hne rfl).elim
    · exact hd _ h''
    · exact (hd _ h').symm
    exact hv.2 _ h' _ h'' hne
  have := hmax _ hp
  rw [card_insert_of_notMem hn'] at this
  omega

def units (H : Finset (I × I)) (e : I × I) : ℝ := if e ∈ H then 1 else 0

omit [Fintype I] in
theorem ends_card (e : I × I) : ((ends e).card : ℝ) ≤ 2 := by
  have h : (ends e).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  exact_mod_cast h

theorem Matching.through (h : Matching E H) (i : I) :
    Allocation.through ends (units H) i = if i ∈ covered H then 1 else 0 := by
  rw [Allocation.through,sum_filter]
  split
  next h' =>
    obtain ⟨e,he,hi⟩ := mem_biUnion.mp h'
    rw [sum_eq_single_of_mem e (mem_univ e)]
    · simp [units,he,hi]
    intro d hd hne
    split
    next hi' =>
      have h' : d ∉ H := fun hh => disjoint_left.mp (h.2 d hh e he hne) hi' hi
      simp [units,h']
    rfl
  next h' =>
    refine sum_eq_zero fun e he => ?_
    split
    next hi =>
      have h'' : e ∉ H := fun he' => h' (mem_biUnion.mpr ⟨e,he',hi⟩)
      simp [units,h'']
    rfl

theorem Matching.feasible (h : Matching E H) :
    Allocation.Feasible ends (fun e => if E e then 1 else 0) (units H) := by
  refine ⟨fun e => by unfold units; split <;> norm_num, fun e => ?_, fun i => ?_⟩
  · by_cases he : e ∈ H
    · simp [units,he,h.1 e he]
    simp only [units,ite_eq_right he]
    split <;> norm_num
  rw [h.through]
  split <;> norm_num

end Rejection

end LinearCycles.ListChoice
end
