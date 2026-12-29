module

public import LinearCycles.ExitWiring

/-! Transfer both density estimates to subsets of a source fiber, counting one outgoing label per permutation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

namespace Mix
omit [Fintype E] in
theorem internal_sum {I : Type} [Fintype I] (S : Finset E) (π : I → Perm E) :
    (internal S π).card = ∑ x ∈ S, (univ.filter fun j => π j x ∈ S).card := by
  unfold internal
  have hh {A : Type} (T : Finset A) (p : A → Prop) [DecidablePred p] :
      (T.filter p).card = ∑ x ∈ T, if p x then (1:ℕ) else 0 := by simp
  rw [hh,sum_product_right]
  exact sum_congr rfl fun x _ => (hh _ _).symm
end Mix

variable {src : E → V} {m : E → Prop} {x y : E} {v : V}
namespace Wiring
variable (w : Wiring src m)

def links (S : Finset E) (x : E) := (univ.filter fun j => w.target j x ∈ S).card
variable {S : Finset E}

theorem density (hs : S ⊆ primary src m v) :
    (2*S.card ≤ (primary src m v).card → ∑ x ∈ S, w.links S x ≤ 800*S.card) ∧
    (10^9*S.card ≤ (primary src m v).card → ∑ x ∈ S, w.links S x ≤ 10*S.card) := by
  let U := S.subtype (· ∈ primary src m v)
  have hu : U.card = S.card := by
    unfold U
    rw [card_subtype,filter_mem_eq_inter,inter_eq_left.mpr hs]
  have he : (Mix.internal U (w.turn v)).card = ∑ x ∈ S, w.links S x := by
    rw [Mix.internal_sum]
    refine sum_bij (fun x _ => x.val) (fun _ h => mem_subtype.mp h)
      (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
    · exact fun y hy => ⟨⟨y,hs hy⟩,mem_subtype.mpr hy,rfl⟩
    intro x _
    unfold links
    let : DecidableEq ↥(primary src m v) := fun _ _ => Classical.propDecidable _
    refine congrArg Finset.card (filter_congr (fun j _ => ?_))
    rw [w.at_primary j x.property]
    exact mem_subtype
  have h := And.intro ((w.sparse v).1 U) ((w.sparse v).2 U)
  rw [he,hu,Fintype.card_coe] at h
  exact h

theorem links_mono {T : Finset E} (h : S ⊆ T) (x : E) :
    w.links S x ≤ w.links T x :=
  card_le_card (fun _ hj => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hj).2⟩)

end Wiring

end LinearCycles.Tour
end
