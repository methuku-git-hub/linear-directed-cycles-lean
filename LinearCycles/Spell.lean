module

public import LinearCycles.Parts

/-! A connected set can be listed with two new steps per additional
point. The listing may repeat points. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} {X : Digraph V} {r : ℕ}

def reads (R : V → V → Prop) : V → List V → Prop
  | _,[] => True
  | a,b::l => R a b ∧ reads R b l

theorem detour {R : V → V → Prop} {x y : V} (h : R x y) (h' : R y x)
    (a : V) (l : List V) (hl : reads R a l) (hx : x ∈ l) :
    ∃ m, reads R a m ∧ m.toFinset = insert y l.toFinset ∧ m.length = l.length+2 := by
  induction l generalizing a with
  | nil => simp at hx
  | cons b l ih =>
    obtain ⟨hab,hb⟩ := hl
    rcases List.mem_cons.mp hx with e|he
    · subst b
      exact ⟨x::y::x::l,⟨hab,h,h',hb⟩,by ext; simp,by simp⟩
    obtain ⟨m,hm,hu,hn⟩ := ih b hb he
    exact ⟨b::m,⟨hab,hm⟩,by simp [hu,insert_comm],by simp [hn]⟩

variable {U : Finset V}

theorem frontier (hu : Linked X r U) (S : Finset V) (hn : S.Nonempty) (hs : S ⊂ U) :
    ∃ x ∈ S, ∃ y ∈ U, y ∉ S ∧ ReachWithin (undirected X) r x y := by
  by_contra! h
  obtain ⟨x,hx⟩ := hn
  have he (y) (hy : Reachable (step X r U) x y) : y ∈ S := by
    induction hy with
    | refl => exact hx
    | tail _ e ih =>
      by_contra hn
      exact h _ ih _ e.2.1 hn e.2.2
  exact hs.2 (fun y hy => he y (hu _ (hs.1 hx) _ hy))

theorem spell (hu : Linked X r U) (v : V) (h : Near X r U v) :
    ∃ l, reads (ReachWithin (undirected X) r) v l ∧ l.toFinset = U ∧
      l.length + 1 = 2 * U.card := by
  let R := ReachWithin (undirected X) r
  have aux (n : ℕ) (l : List V) (hl : reads R v l)
      (hs : l.toFinset ⊆ U) (hn : l.toFinset.Nonempty)
      (hc : l.length+1 = 2*l.toFinset.card) (hd : U.card ≤ l.toFinset.card+n) :
      ∃ m, reads R v m ∧ m.toFinset = U ∧ m.length+1 = 2*U.card := by
    induction n generalizing l with
    | zero =>
      have e := eq_of_subset_of_card_le hs (by simpa using hd)
      exact ⟨l,hl,e,by rwa [← e]⟩
    | succ n ih =>
      by_cases he : l.toFinset = U
      · exact ⟨l,hl,he,by rwa [← he]⟩
      obtain ⟨x,hx,y,hy,hy',e⟩ := frontier hu _ hn (Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩)
      obtain ⟨m,hm,hm',hL⟩ := detour e (reverse_underlying e) v l hl (List.mem_toFinset.mp hx)
      have hc' : m.toFinset.card = l.toFinset.card+1 := by
        rw [hm',card_insert_of_notMem hy']
      exact ih m hm (by rw [hm']; exact insert_subset hy hs)
        (by rw [hm']; exact insert_nonempty _ _) (by omega) (by omega)
  obtain ⟨x,hx,he⟩ := h
  exact aux U.card [x] ⟨reverse_underlying he,trivial⟩ (by simpa using hx) (by simp)
    (by simp) (by omega)

end LinearCycles.Region
end
