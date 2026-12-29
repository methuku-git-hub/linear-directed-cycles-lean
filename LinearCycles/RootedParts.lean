module

public import LinearCycles.ExitBinomial

/-! Keep exactly the components of a deleted set that meet a specified list. An equivalent growth condition permits a direct counting argument. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

def Rooted (N : E → Finset E) (C W : Finset E) : Prop :=
  ∀ U ⊆ W, U ≠ W → ∃ x ∈ W, x ∉ U ∧ (x ∈ C ∨ ∃ y ∈ U, x ∈ N y)

theorem Rooted.start (h : Rooted N C W) (hw : W.Nonempty) : C.Nonempty := by
  obtain ⟨x,_,_,hx⟩ := h ∅ (empty_subset _) (Ne.symm hw.ne_empty)
  exact ⟨x,by simpa using hx⟩

theorem Rooted.miss (h : Rooted N C W) (hx : x ∉ W) : Rooted N (C.erase x) W := by
  intro U hu he
  obtain ⟨y,hy,hy',hr⟩ := h U hu he
  exact ⟨y,hy,hy',hr.imp_left (fun hg => mem_erase.mpr ⟨fun e => hx (e ▸ hy),hg⟩)⟩

theorem Rooted.hit (h : Rooted N C W) (hx : x ∈ W) :
    Rooted N (C.erase x ∪ N x) (W.erase x) := by
  intro U hu he
  have hi : insert x U ≠ W := by
    intro hh
    have ho : x ∉ U := fun h' => notMem_erase _ _ (hu h')
    exact he (by rw [← hh,erase_insert ho])
  obtain ⟨z,hz,hz',hr⟩ := h _ (insert_subset hx (hu.trans (erase_subset _ _))) hi
  have hn := not_or.mp (mt mem_insert.mpr hz')
  refine ⟨z,mem_erase.mpr ⟨hn.1,hz⟩,hn.2,?_⟩
  rcases hr with h₁|⟨y,hy,hy'⟩
  · exact .inl (mem_union_left _ (mem_erase.mpr ⟨hn.1,h₁⟩))
  rcases mem_insert.mp hy with rfl|hy
  · exact .inl (mem_union_right _ hy')
  exact .inr ⟨y,hy,hy'⟩

def Closed (N : E → Finset E) (W U : Finset E) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∀ ⦃y⦄, y ∈ W → y ∈ N x → y ∈ U

theorem rooted_part (N : E → Finset E) (C W : Finset E) :
    ∃ U ⊆ W, W ∩ C ⊆ U ∧ Closed N W U ∧ Rooted N C U := by
  let D := W.powerset.filter fun U => W ∩ C ⊆ U ∧ Closed N W U
  have hw : W ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    inter_subset_left,fun _ _ _ hy _ => hy⟩
  obtain ⟨U,hu,hmin⟩ := exists_min_image D Finset.card ⟨W,hw⟩
  obtain ⟨hs,hc,hb⟩ := mem_filter.mp hu
  have h := mem_powerset.mp hs
  refine ⟨U,h,hc,hb,?_⟩
  intro T ht he
  by_contra! hn
  have ht' : T ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (ht.trans h),?_,?_⟩
    · intro x hx
      by_contra hx'
      exact (hn x (hc hx) hx').1 (mem_inter.mp hx).2
    intro x hx y hy hn'
    by_contra hy'
    exact (hn y (hb (ht hx) hy hn') hy').2 x hx hn'
  exact he (eq_of_subset_of_card_le ht (hmin T ht'))

end LinearCycles.Cascade
end
