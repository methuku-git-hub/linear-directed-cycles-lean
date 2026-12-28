module

public import DirectedCycles.Paths

/-! Closing a longest path at one of its first vertex's predecessors. -/

@[expose] public section
namespace LinearCycles
open DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {D : Digraph V}

/-- Minimum indegree d gives a cycle on at least d+1 vertices. -/
theorem degree_cycle [Nonempty V] (hl : Loopless D) {d : ℕ} (hd : 0 < d)
    (h : ∀ v, d ≤ {x | D x v}.ncard) :
    ∃ C : Cycle D, d + 1 ≤ C.length := by
  let P : ℕ → Prop := fun k => ∃ y : V, ∃ l : List V, l.length = k ∧
    (y :: l).Nodup ∧ (y :: l).IsChain D
  have h0 : P 0 := ⟨Classical.arbitrary V,[],rfl,by simp,.singleton _⟩
  obtain ⟨y,l,hk,hn,hc⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) h0
  have hm (x : V) (hx : D x y) : x ∈ l := by
    by_contra ha
    have hne : x ≠ y := by rintro rfl; exact hl x hx
    have hh : (x :: y :: l).Nodup := List.nodup_cons.mpr ⟨by simp [hne,ha],hn⟩
    have he : P (y::l).length := ⟨x,y::l,rfl,hh,.cons_cons hx hc⟩
    have hu := Nat.le_findGreatest hn.length_le_card he
    rw [← hk] at hu
    simp at hu
  have hex : ∃ x, D x y ∧ x ∉ l.take (d-1) := by
    by_contra! he
    have hh : {x | D x y} ⊆ (↑(l.take (d-1)).toFinset : Set V) :=
      fun x hx => List.mem_toFinset.mpr (he x hx)
    have ht := (h y).trans (Set.ncard_le_ncard hh)
    rw [Set.ncard_coe_finset] at ht
    have hu := ht.trans (List.toFinset_card_le _)
    simp only [List.length_take] at hu
    omega
  obtain ⟨x,hx,ha⟩ := hex
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (hm x hx)
  have him : d-1 ≤ i := by
    by_contra! hu
    exact ha (List.mem_iff_getElem.mpr ⟨i,by simp [hi,hu],by simp⟩)
  let a := (y::l).take (i+2)
  have hlen : a.length = i+2 := by simp [a]; omega
  have hlast : a.getLast? = some l[i] := by
    unfold a
    rw [List.getLast?_take]
    simp [hi]
  have hchain : CircularChain D a := by
    refine ⟨hc.take _,?_⟩
    intro u hu v hv
    have h1 : u = l[i] := by simpa [hlast,eq_comm] using hu
    have h2 : v = y := by simpa [a,eq_comm] using hv
    rwa [h1,h2]
  let C := cycleOfList a (hn.sublist (List.take_sublist _ _)) (by omega) hchain
  exact ⟨C,show d+1 ≤ a.length by omega⟩

theorem dense_case [Nonempty V] (hl : Loopless D) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ v, δ * Nat.card V ≤ ({x | D x v}.ncard : ℝ)) :
    ∃ C : Cycle D, δ * Nat.card V ≤ (C.length : ℝ) := by
  let d := ⌈δ * Nat.card V⌉₊
  have hd : 0 < d := Nat.ceil_pos.mpr (mul_pos hδ (Nat.cast_pos.mpr Nat.card_pos))
  obtain ⟨C,hC⟩ := degree_cycle hl hd fun v => Nat.ceil_le.mpr (h v)
  exact ⟨C,(Nat.le_ceil _).trans (by exact_mod_cast (show d ≤ C.length by omega))⟩

end LinearCycles
