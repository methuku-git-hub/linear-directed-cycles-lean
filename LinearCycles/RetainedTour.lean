module

public import LinearCycles.ClosedExits
public import LinearCycles.Restricted

/-! The graph induced by the retained exits stays connected, so every matched arrival uses one of its originally reserved exits on a single Euler tour. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable {src : E → V} {m : E → Prop} {x y : E} {v : V}
namespace Wiring
variable (w : Wiring src m)
variable {S : Finset E}

def induced (S : Finset E) : Digraph ↥S := fun x y => undirected w.edge x.val y.val

theorem induces (hs : w.Stable S) : ExitGraph (corestrict src S) (w.induced S) := by
  refine ⟨fun _ _ h => Or.elim h (fun h => w.common h) (fun h => (w.common h).symm),
    fun _ _ h => Or.symm h,?_⟩
  intro x y he
  let P : E → Prop := fun z => ∃ hz : z ∈ S, ∃ n, ReachWithin (w.induced S) n x ⟨z,hz⟩
  have hp : w.Closed S P := by
    rintro a ha b hb he ⟨ha',n,hn⟩
    exact ⟨hb,n+1,hn.trans (.arc he)⟩
  obtain ⟨_,h⟩ := w.closed_all hs hp x.property y.property he ⟨x.property,0,.refl _ _⟩
  exact h

abbrev vicinity (x : E) := LinearCycles.around w.edge 3 x

theorem near_self (x : E) : x ∈ w.vicinity x :=
  mem_around.mpr ((ReachWithin.refl _ _).mono (Nat.zero_le _))

theorem near_symm (h : y ∈ w.vicinity x) : x ∈ w.vicinity y :=
  mem_around.mpr (reverse_underlying (mem_around.mp h))

theorem near_source (h : y ∈ w.vicinity x) : src x = src y := by
  obtain ⟨p,hp⟩ := mem_around.mp h
  clear hp h
  induction p with
  | nil => rfl
  | cons _ h ih => exact ih.trans (Or.elim h (fun h => w.common h) (fun h => (w.common h).symm))

theorem tour (hs : w.Stable S) (dst : E → V)
    (hc : Crosses (corestrict src S) (corestrict dst S)) (hn : 2 ≤ Fintype.card ↥S)
    (π : Perm ↥S) (hπ : ∀ x, src (π x).val = dst x.val) :
    ∃ e : Fin (Fintype.card ↥S) ≃ ↥S, ∀ i,
      src (e (finRotate _ i)).val = dst (e i).val ∧
        (e (finRotate _ i)).val ∈ w.vicinity (π (e i)).val := by
  obtain ⟨e,he⟩ := euler_three _ _ (w.induces hs) π hπ hc hn
  exact ⟨e,fun i => ⟨(he i).1,mem_around.mpr ((he i).2.map Subtype.val (fun _ _ h => h))⟩⟩

end Wiring

end LinearCycles.Tour
end
