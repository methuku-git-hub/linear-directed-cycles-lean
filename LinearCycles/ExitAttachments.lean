module

public import LinearCycles.ExitWiring

/-! At most two optional exits use each mandatory parent. Edges join exits at the same center. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable {src : E → V} {m : E → Prop} {x y : E} {v : V}
namespace Wiring
variable (w : Wiring src m)

theorem parent_info (x : E) : src (w.parent x) = src x ∧ m (w.parent x) := by
  by_cases h : m x
  · simp [parent,position,h]
  rw [parent,w.at_extra (mem_extra.mpr ⟨rfl,h⟩)]
  exact mem_primary.mp (Subtype.property _)

theorem parent_eq (hx : m x) : w.parent x = x := by simp [parent,position,hx]

theorem position_injective (hx : ¬m x) (hy : ¬m y) (he : w.position x = w.position y) :
    x = y := by
  have hh : w.parent x = w.parent y := congrArg Prod.fst he
  have hs := (w.parent_info x).1.symm.trans ((congrArg src hh).trans (w.parent_info y).1)
  rw [w.at_extra (mem_extra.mpr ⟨hs,hx⟩),
      w.at_extra (mem_extra.mpr ⟨rfl,hy⟩)] at he
  exact congrArg Subtype.val ((w.place (src y)).injective
    (Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun z : E × Bool => z.2) he)))

def children (S : Finset E) := univ.filter fun x => ¬ m x ∧ w.parent x ∈ S

theorem two_children (S : Finset E) : (w.children S).card ≤ 2*S.card := by
  have he : 2*S.card = (S ×ˢ (univ : Finset Bool)).card := by
    rw [card_product,card_univ,Fintype.card_bool,mul_comm]
  rw [he]
  apply card_le_card_of_injOn w.position
  · exact fun _ h => mem_product.mpr ⟨(mem_filter.mp h).2.2,mem_univ _⟩
  exact fun _ h _ h' => w.position_injective (mem_filter.mp h).2.1 (mem_filter.mp h').2.1

def edge (x y : E) : Prop :=
  (m x ∧ ∃ j, w.target j x = y) ∨ (¬ m x ∧ w.parent x = y)

theorem common (h : w.edge x y) : src x = src y := by
  rcases h with ⟨hx,j,rfl⟩|⟨_,rfl⟩
  · exact (w.target_info j hx).1.symm
  exact (w.parent_info _).1.symm

theorem out_count (x : E) : (univ.filter (w.edge x)).card ≤ 1001 := by
  let S := univ.image fun j => w.target j x
  have hs : S.card ≤ 1000 := card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  have ht : univ.filter (w.edge x) ⊆ insert (w.parent x) S := by
    intro y hy
    rcases (mem_filter.mp hy).2 with ⟨_,j,rfl⟩|⟨_,rfl⟩
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))
    exact mem_insert_self _ _
  exact (card_le_card ht).trans ((card_insert_le _ _).trans (by omega))

end Wiring

end LinearCycles.Tour
end
