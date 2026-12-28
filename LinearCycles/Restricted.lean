module

public import LinearCycles.ShortTour

/-! Passing from all surviving arcs to the exactly balanced subfamily.
Removing arcs can only reduce the number of conflicts. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv
open scoped Classical

variable {E : Type} [Fintype E]

variable {V X : Type} (src dst : E → V) (sites : E → E → Set X)
  (A : Finset (Cell E)) (S : Finset E)

def corestrict (f : E → V) (S : Finset E) : ↥S → V := fun a => f a.val
def trace (f : E → E → Set X) (S : Finset E) : ↥S → ↥S → Set X :=
  fun a b => f a.val b.val

def forget (p : Cell ↥S) : Cell E := (p.1.val,p.2.val)

omit [Fintype E] in
theorem forget_inj : Function.Injective (forget S) := by
  intro a b e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

def restricted := univ.filter fun p => forget S p ∈ A

omit [Fintype E] in
theorem at_row (a : E) (p : Cell E) : p ∈ row A a ↔ p ∈ A ∧ p.1 = a := mem_filter

omit [Fintype E] in
theorem at_col (a : E) (p : Cell E) : p ∈ col A a ↔ p ∈ A ∧ p.2 = a := mem_filter

omit [Fintype E] in
theorem restricted_row (a : ↥S) :
    (row (restricted A S) a).card ≤ (row A a.val).card := by
  refine card_le_card_of_injOn (forget S) ?_ (forget_inj S).injOn
  intro p hp
  obtain ⟨h,e⟩ := (at_row _ a p).mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp h).2,congrArg Subtype.val e⟩

omit [Fintype E] in
theorem restricted_col (a : ↥S) :
    (col (restricted A S) a).card ≤ (col A a.val).card := by
  refine card_le_card_of_injOn (forget S) ?_ (forget_inj S).injOn
  intro p hp
  obtain ⟨h,e⟩ := (at_col _ a p).mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp h).2,congrArg Subtype.val e⟩

theorem restricted_valid (p : Cell ↥S)
    (hp : p ∈ cells (corestrict src S) (corestrict dst S)) (ha : p ∉ restricted A S) :
    forget S p ∈ cells src dst ∧ forget S p ∉ A :=
  ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩,
    fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem restricted_overlaps (a : Cell ↥S) :
    (overlaps (corestrict src S) (corestrict dst S) (trace sites S) a).card ≤
      (overlaps src dst sites (forget S a)).card := by
  refine card_le_card_of_injOn (forget S) ?_ (forget_inj S).injOn
  intro p hp
  obtain ⟨h,e₁,e₂,e₃,e₄,hw⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
    fun he => e₁ (Subtype.ext he),fun he => e₂ (Subtype.ext he),
    fun he => e₃ (Subtype.ext he),fun he => e₄ (Subtype.ext he),hw⟩

theorem exits_le (v : V) :
    (exits (corestrict src S) v).card ≤ (exits src v).card := by
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩

theorem exits_ge (v : V) (required : E → Prop) (h : ∀ i, required i → i ∈ S) :
    (univ.filter fun i => src i = v ∧ required i).card ≤
      (exits (corestrict src S) v).card := by
  have hs : (univ.filter fun i => src i = v ∧ required i) ⊆
      (exits (corestrict src S) v).image Subtype.val := by
    intro i hi
    obtain ⟨he,hr⟩ := (mem_filter.mp hi).2
    exact mem_image.mpr ⟨⟨i,h i hr⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  exact (card_le_card hs).trans card_image_le

end LinearCycles.Tour
end
