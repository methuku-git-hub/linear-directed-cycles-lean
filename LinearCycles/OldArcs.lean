module

public import LinearCycles.ActiveLists
public import LinearCycles.KeptSides

/-! An arc surviving the deletion has a canonical representative in the original sample. This embedding preserves local counts and all remaining mandatory arcs. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

open Cascade
variable (S : Finset (Active R))

def afterLoss (S : Finset (Active R)) (d : Bool) := R d \ dropSet S

theorem after_union : unionArcs (afterLoss S) = unionArcs R \ dropSet S := by
  ext
  simp only [unionArcs,afterLoss,mem_union,mem_sdiff]
  tauto

def oldArc (x : Active (afterLoss S)) : Active R :=
  ⟨x.val,(mem_sdiff.mp (show x.val ∈ unionArcs R \ dropSet S by
    rw [← after_union]; exact x.property)).1⟩

theorem oldArc_inj : Function.Injective (oldArc S) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : Active R => z.val) h)

theorem oldArc_kept (x : Active (afterLoss S)) : oldArc S x ∉ S := by
  have hx : x.val ∈ unionArcs R \ dropSet S := by rw [← after_union]; exact x.property
  exact fun h => (mem_sdiff.mp hx).2 ((drop_mem _).mpr h)

theorem retained_of_image {A : Finset (Active (afterLoss S))}
    (ha : ∀ x, must x → x ∈ A) : Retains S (A.image (oldArc S)) must := by
  constructor
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    simp only [mem_sdiff,mem_univ,true_and]
    exact oldArc_kept S y
  intro x hx hm
  have he : x.val ∈ afterLoss S false :=
    mem_sdiff.mpr ⟨hm,fun h => hx ((drop_mem _).mp h)⟩
  let y : Active (afterLoss S) := ⟨x.val,mem_union_left _ he⟩
  exact mem_image.mpr ⟨y,ha y he,Subtype.ext rfl⟩

theorem old_side (A : Finset (Active (afterLoss S))) (v : V) (b : Bool) :
    (Cascade.side start finish (A.image (oldArc S)) b v).card =
      (Cascade.side start finish A b v).card := by
  have he : Cascade.side start finish (A.image (oldArc S)) b v =
      (Cascade.side start finish A b v).image (oldArc S) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ha,hb⟩ := mem_side.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨y,mem_side.mpr ⟨hy,by cases b <;> exact hb⟩,rfl⟩
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_side.mp hy
    exact mem_side.mpr ⟨mem_image_of_mem _ ha,by cases b <;> exact hb⟩
  rw [he,card_image_of_injective _ (oldArc_inj S)]

end LinearCycles.Tests
end
