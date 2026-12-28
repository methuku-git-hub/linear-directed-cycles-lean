module

public import LinearCycles.FaceTree
public import LinearCycles.CycleUpper

/-! Expand each polygon visit to the two or three vertices in its
directed triangle. -/

@[expose] public section
open DirectedCycles
namespace LinearCycles.Honeycomb
variable {m h : ℕ}

def segment (u : Node m) (i j : Fin 3) : List (Vertex m) :=
  if j = i+1 then [(u,i),(u,j)] else [(u,i),(u,i+1),(u,j)]

theorem segment_length (u : Node m) (i j : Fin 3) (he : i ≠ j) :
    2*((segment u i j).length:ℤ) = 5 + bend i j := by
  unfold segment bend
  split_ifs <;> simp_all

theorem segment_chain (u : Node m) (i j : Fin 3) (he : i ≠ j) :
    (segment u i j).Nodup ∧ (segment u i j).IsChain (graph m) := by
  have h1 : ∀ t : Fin 3, t ≠ t+1 := by decide
  have h2 : ∀ i j : Fin 3, i ≠ j → j ≠ i+1 → j = i+1+1 := by decide
  unfold segment
  split
  · rename_i h
    subst j
    exact ⟨by simp [h1 i],.cons_cons (Or.inl rfl) (.singleton _)⟩
  · rename_i h
    refine ⟨by simp [h1 i,he,Ne.symm h],.cons_cons (Or.inl rfl) (.cons_cons ?_ (.singleton _))⟩
    exact Or.inl (Prod.ext rfl (h2 i j he h))

theorem segment_node (u : Node m) (i j : Fin 3) {v : Vertex m} (hv : v ∈ segment u i j) :
    v.1 = u := by
  unfold segment at hv
  split at hv
  · simp at hv; rcases hv with rfl|rfl <;> rfl
  · simp at hv; rcases hv with rfl|rfl|rfl <;> rfl

theorem expand {E : ℕ → Vertex m} (P : Polygon E h) :
    ∃ C : Cycle (graph m), 2*(C.length:ℤ) = 5*h + turns E h := by
  let f := finRotate h
  have hh := P.length
  have he : ∀ i : Fin h, E (f i).val = E (i.val+1) := by
    intro i
    let _ : NeZero h := ⟨by omega⟩
    unfold f
    rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < h),
      periodic_mod E P.per]
  let l := fun i : Fin h => segment (E (i.val+1)).1 (E i.val).2 (E (i.val+1)).2
  have hne : ∀ i, l i ≠ [] := by intro i; unfold l segment; split <;> simp
  have hd : ∀ i j, i ≠ j → (l i).Disjoint (l j) := by
    intro i j hij
    apply List.disjoint_left.mpr
    intro x hx hy
    apply hij
    apply f.injective
    apply P.injective
    change (E (f i).val).1 = (E (f j).val).1
    rw [he,he]
    exact (segment_node _ _ _ hx).symm.trans (segment_node _ _ _ hy)
  have hj : ∀ i, ∀ x ∈ (l i).getLast?, ∀ y ∈ (l (f i)).head?, graph m x y := by
    intro i x hx y hy
    have he1 : ∀ j, (l j).getLast? = some (E (j.val+1)) := by
      intro j; unfold l segment; split <;> simp
    have he2 : ∀ j, (l j).head? = some (cross (E j.val)) := by
      intro j
      unfold l segment
      rw [P.link]
      split <;> rfl
    rw [he1,Option.mem_some_iff] at hx
    rw [he2,he,Option.mem_some_iff] at hy
    subst x y
    exact Or.inr rfl
  obtain ⟨C,hlen,_⟩ := cycle_of_disjoint_segments (by omega : 2 ≤ h) l hne
    (fun i => (segment_chain _ _ _ (P.change i.val)).1) hd
    (fun i => (segment_chain _ _ _ (P.change i.val)).2) hj
  refine ⟨C,?_⟩
  rw [hlen,Nat.cast_sum,Finset.mul_sum]
  have hx : ∀ i, 2*((l i).length:ℤ) = 5 + bend (E i.val).2 (E (i.val+1)).2 :=
    fun i => segment_length _ _ _ (P.change _)
  simp_rw [hx]
  rw [Finset.sum_add_distrib,Fin.sum_univ_eq_sum_range
    (fun i => bend (E i).2 (E (i+1)).2)]
  simp [turns,mul_comm]

theorem odd_exact [NeZero m] (hm : 3 ≤ m) (ho : Odd m) :
    (∃ C : Cycle (graph m), C.length = 5*m^2+3) ∧
    ∀ C : Cycle (graph m), C.length ≤ 5*m^2+3 := by
  obtain ⟨l,a,hr,hn,hl,ht⟩ := Face.odd_boundary hm ho
  have hm' : 2 ≤ m := by omega
  obtain ⟨E,P,he⟩ := polygon_of_route hr (by nlinarith) hn
  obtain ⟨C,hc⟩ := expand P
  have hu := five_upper hm' C
  exact ⟨⟨C,by omega⟩,five_upper hm'⟩

end LinearCycles.Honeycomb
