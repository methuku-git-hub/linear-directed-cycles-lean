module

public import LinearCycles.ArcDegrees

/-! Pull each test back to the sampled arcs. Projecting a deletion to the original arc type counts each lost member exactly once. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

open Cascade

def listed (R : Bool → Finset (Arc V)) (M : Finset (Arc V)) :=
  univ.filter fun x : Active R => x.val ∈ M

theorem listed_count (R : Bool → Finset (Arc V)) (M : Finset (Arc V)) :
    (listed R M).card ≤ countIn (R false) M + countIn (R true) M := by
  refine le_trans ?_ (card_union_le (M ∩ R false) (M ∩ R true))
  rw [← inter_union_distrib_left]
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  exact fun x hx => mem_inter.mpr ⟨(mem_filter.mp hx).2,x.property⟩

def dropSet (S : Finset (Active R)) := S.image Subtype.val

theorem drop_mem {S : Finset (Active R)} (x : Active R) :
    x.val ∈ dropSet S ↔ x ∈ S := by
  simp [dropSet]

theorem drop_count (S : Finset (Active R)) (M : Finset (Arc V)) :
    ∑ e ∈ M, indicator (dropSet S) e = ((S ∩ listed R M).card:ℝ) := by
  rw [count_sum,countIn]
  have he : M ∩ dropSet S = (S ∩ listed R M).image Subtype.val := by
    ext e
    constructor
    · intro h
      obtain ⟨hm,hd⟩ := mem_inter.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,hm⟩⟩,rfl⟩
    intro h
    obtain ⟨x,hh,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hm⟩ := mem_inter.mp hh
    exact mem_inter.mpr ⟨(mem_filter.mp hm).2,(drop_mem _).mpr hx⟩
  rw [he,card_image_of_injective _ Subtype.val_injective]

include s in
theorem fiber_list {v : V} {b : Bool} :
    fiber (start (R := R)) finish b v ⊆ listed R (node Z W v b) := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,(mem_line _ _).mpr ⟨active_mem s x,?_⟩⟩
  cases b
  · exact mem_fiber.mp hx
  exact mem_fiber.mp hx

end LinearCycles.Tests
end
