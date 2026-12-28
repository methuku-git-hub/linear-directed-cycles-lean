module

public import LinearCycles.Barycentric

/-! The indicator for using each prescribed color exactly once.
Its boundary counts full sets with a single additional color. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Subdivision
open Finset
open scoped Classical

variable {A I : Type}

variable (c : A → I)

def matchSet : Finset I → Test A
  | S,[] => if S = ∅ then 1 else 0
  | S,a::l => if c a ∈ S then matchSet (S.erase (c a)) l else 0

theorem match_support {S : Finset I} {l : List A} (h : matchSet c S l ≠ 0) :
    ∀ i ∈ S, ∃ a ∈ l, c a = i := by
  induction l generalizing S with
  | nil =>
    have he : S = ∅ := by by_contra hh; simp [matchSet,hh] at h
    simp [he]
  | cons a l ih =>
    rw [matchSet] at h
    split at h
    · intro i hi
      by_cases he : i = c a
      · exact ⟨a,List.mem_cons_self,he.symm⟩
      obtain ⟨b,hb,hb'⟩ := ih h i (mem_erase.mpr ⟨he,hi⟩)
      exact ⟨b,List.mem_cons_of_mem _ hb,hb'⟩
    exact False.elim (h rfl)

theorem match_prepend {S : Finset I} {a : A} (h : c a ∈ S) :
    prepend a (matchSet c S) = matchSet c (S.erase (c a)) := by
  funext l; rw [prepend,matchSet,ite_eq_left h]

theorem match_missing {S : Finset I} {a : A} (h : c a ∉ S) :
    prepend a (matchSet c S) = 0 := by
  funext l; rw [prepend,matchSet,ite_eq_right h]; rfl

variable [Fintype I]

theorem match_side (S : Finset I) (l : List A) :
    side (matchSet c S) l = ∑ i, if i ∈ S then 0 else matchSet c (insert i S) l := by
  induction l generalizing S with
  | nil => simp [side,matchSet]
  | cons a l ih =>
    rw [side]
    by_cases ha : c a ∈ S
    · rw [match_prepend c ha,ih]
      have he : (∑ i, if i ∈ S.erase (c a) then 0 else matchSet c (insert i (S.erase (c a))) l) =
          (∑ i, if i = c a then matchSet c S l else 0) +
            (∑ i, if i ∈ S then 0 else matchSet c (insert i S) (a::l)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i = c a
        · simp [hi,ha]
        by_cases h' : i ∈ S
        · simp [mem_erase,hi,h']
        simp [mem_erase,hi,h',matchSet,ha,erase_insert_of_ne hi]
      rw [he,Finset.sum_ite_eq',ite_eq_left (mem_univ _),← add_assoc,cancel₂,zero_add]
    rw [match_missing c ha,side_zero,add_zero]
    symm
    rw [sum_eq_single (c a)]
    · simp [ha,matchSet]
    · intro i _ hi
      simp [matchSet,hi.symm,ha]
    simp

end LinearCycles.Subdivision
end
