module

public import LinearCycles.EveryRectangle
public import LinearCycles.Balance

/-! A deficient set of rows would have a deficient fiber. Apply Hall on all retained arcs to obtain a single permutation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable {V : Type} {src dst : E → V} {A B T : Finset E} {O F : Finset (Cell E)}
  {K : ℝ} {b : Bool} {v : V}

theorem Meets.each (h : Meets src dst T O) (ha : A ⊆ T)
    (hn : ∀ x ∈ A, ∀ y ∈ T, (x,y) ∈ O → y ∈ B) (v : V) :
    (side src dst A false v).card ≤ (side src dst B true v).card := by
  let L := side src dst A false v
  let R := side src dst T true v
  have hl : L ⊆ side src dst T false v := by
    intro x hx
    exact mem_side.mpr ⟨ha (mem_side.mp hx).1,(mem_side.mp hx).2⟩
  have hr : R ∩ B ⊆ side src dst B true v := fun _ hx =>
    mem_side.mpr ⟨(mem_inter.mp hx).2,(mem_side.mp (mem_inter.mp hx).1).2⟩
  refine le_trans ?_ (card_le_card hr)
  by_contra! hc
  have hu : R.card < L.card + (R \ B).card := by
    change (R ∩ B).card < L.card at hc
    have := card_sdiff_add_card_inter R B
    omega
  obtain ⟨q,hq⟩ := h v L (R \ B) hl sdiff_subset hu
  obtain ⟨ho,hx,hy⟩ := mem_rect.mp hq
  obtain ⟨hy,hb⟩ := mem_sdiff.mp hy
  exact hb (hn _ (mem_side.mp hx).1 _ (mem_side.mp hy).1 ho)

theorem side_sum [Fintype V] (src dst : E → V) (T : Finset E) (b : Bool) :
    (∑ v, (side src dst T b v).card) = T.card := by
  simpa only [side,mem_univ,filter_true] using
    sum_card_fiberwise_eq_card_filter T univ (port src dst b)

theorem Meets.hall [Fintype V] (h : Meets src dst T O) (ha : A ⊆ T)
    (hn : ∀ x ∈ A, ∀ y ∈ T, (x,y) ∈ O → y ∈ B) : A.card ≤ B.card := by
  simpa only [side_sum] using sum_le_sum (s := univ) (fun v _ => h.each ha hn v)

def Uses (O : Finset (Cell E)) (T : Finset E) (σ : Equiv.Perm ↥T) :=
  ∀ x : T, (x.val,(σ x).val) ∈ O

theorem Meets.perm [Fintype V] (h : Meets src dst T O) :
    ∃ σ : Equiv.Perm ↥T, Uses O T σ := by
  let N := fun x : T => T.filter fun y => (x.val,y) ∈ O
  have hh (s : Finset ↥T) : s.card ≤ (s.biUnion N).card := by
    rw [← card_image_of_injective s Subtype.val_injective]
    apply h.hall
    · intro x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact z.property
    intro x hx y hy ho
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hy,ho⟩⟩
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hh
  let g := fun x => (⟨f x,(mem_filter.mp (hm x)).1⟩ : ↥T)
  have hg : Function.Injective g := fun _ _ he => hf (congrArg Subtype.val he)
  exact ⟨Equiv.ofBijective g hg.bijective_of_finite,fun x => (mem_filter.mp (hm x)).2⟩

end LinearCycles.Cascade
end
