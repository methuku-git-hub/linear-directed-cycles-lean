module

public import LinearCycles.Mesh

/-! Sperner parity on iterated barycentric subdivisions of the
coordinate simplex, with multiplicity and including its proper faces. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Subdivision
open Finset
open scoped Classical

variable {A I : Type}

variable {c : A → I} {v : I → A} {z : List A → A}
  {L : List I} {i : I}

theorem mesh_empty (n : ℕ) (f : Test A) : (divide z)^[n] f [] = f [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih

theorem Sperner.only_face (h : Sperner c v z) (n : ℕ) (hl : L.Nodup) (hi : i ∉ L) :
    side (prepend (v i) ((divide z)^[n] (matchSet c L.toFinset))) (L.map v) = 0 := by
  by_contra he
  obtain ⟨s,hs,he',hne⟩ := side_witness he
  obtain ⟨T,_,rfl⟩ := List.sublist_map_iff.mp hs
  have hh : ¬L.toFinset ⊆ T.toFinset := by
    intro ht
    have h' := card_le_card ht
    rw [List.toFinset_card_of_nodup hl] at h'
    have := h'.trans (List.toFinset_card_le T)
    simp only [List.length_map] at he'
    omega
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hh
  have ha : j ∉ i::T := by
    simp only [List.mem_toFinset] at hj hj'
    exact fun h => (List.mem_cons.mp h).elim (fun he => hi (he ▸ hj)) hj'
  exact hne (h.zero n hj ha)

variable [Fintype I]

theorem Sperner.face (h : Sperner c v z) (n : ℕ) (hi : i ∉ L) :
    (divide z)^[n] (side (matchSet c L.toFinset)) ((i::L).map v) =
    (divide z)^[n] (matchSet c (i::L).toFinset) ((i::L).map v) := by
  apply mesh_congr
  intro t ht
  rw [match_side,sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    by_cases he : j ∈ L.toFinset
    · rw [ite_eq_left he]
    rw [ite_eq_right he]
    by_contra hn
    obtain ⟨a,ha,rfl⟩ := match_support c hn j (mem_insert_self _ _)
    exact (List.mem_cons.mp (h _ _ _ ht a ha)).elim hj (fun h => he (List.mem_toFinset.mpr h))
  simp

theorem Sperner.odd (h : Sperner c v z) (n : ℕ) (hl : L.Nodup) :
    (divide z)^[n] (matchSet c L.toFinset) (L.map v) = 1 := by
  induction L with
  | nil => simp [mesh_empty,matchSet]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [← h.face n hi,rounds_side,List.map_cons,side,h.only_face n hl hi,add_zero,ih hl]

theorem Sperner.full (h : Sperner c v z) (n : ℕ) :
    ∃ t : List A, Mesh z n (univ.toList.map v) t ∧ ∀ i, ∃ a ∈ t, c a = i := by
  have he := h.odd n (univ : Finset I).nodup_toList
  obtain ⟨t,ht,hf⟩ := mesh_witness (ne_of_eq_of_ne he one_ne_zero)
  exact ⟨t,ht,fun i => match_support c hf i (by simp)⟩

end LinearCycles.Subdivision
end
