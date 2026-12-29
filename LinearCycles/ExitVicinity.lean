module

public import LinearCycles.ExitAttachments
public import LinearCycles.LocalSample
public import LinearCycles.CellCount

/-! The symmetric distance-three neighborhood has size at most ten billion, uniformly in the degree. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable {src : E → V} {m : E → Prop} {x y : E} {v : V}
namespace Wiring
variable (w : Wiring src m)

set_option maxRecDepth 4096 in
theorem in_count (x : E) : (univ.filter fun y => w.edge y x).card ≤ 1002 := by
  let A := fun j => univ.filter fun y => m y ∧ w.target j y = x
  have ha (j) : (A j).card ≤ 1 := by
    apply card_le_one.mpr
    intro a h b h'
    obtain ⟨hu,he⟩ := (mem_filter.mp h).2
    obtain ⟨hv,hf⟩ := (mem_filter.mp h').2
    exact w.target_injective j hu hv (he.trans hf.symm)
  have hb : univ.filter (fun y => w.edge y x) ⊆ univ.biUnion A ∪ w.children {x} := by
    intro y hy
    rcases (mem_filter.mp hy).2 with ⟨h,j,hj⟩|⟨h,h'⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,h,hj⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h,mem_singleton.mpr h'⟩)
  have hc : (univ.biUnion A).card ≤ 1000 := by
    refine (price 1 (D := univ) (F := A) (fun _ h => mem_biUnion.mp h) (fun j _ => ha j)).trans ?_
    rw [card_univ,Fintype.card_fin,mul_one]
  exact ((card_le_card hb).trans (card_union_le _ _)).trans
    ((Nat.add_le_add hc (w.two_children {x})).trans (by simp))

def step (x : E) := insert x ((univ.filter (w.edge x)) ∪ (univ.filter fun y => w.edge y x))

theorem step_count (x : E) : (w.step x).card ≤ 2004 := by
  exact (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add (w.out_count x) (w.in_count x))) 1)

theorem ball_bound (x : E) (n : ℕ) : (LinearCycles.around w.edge n x).card ≤ 2004^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    have hi : LinearCycles.around w.edge 0 x ⊆ {x} := by
      intro y h
      rw [mem_around,← relationBall_iff_reachWithin] at h
      exact mem_singleton.mpr h
    exact (card_le_card hi).trans_eq (card_singleton _)
  | succ n ih =>
    rw [pow_succ]
    refine (price 2004 (D := LinearCycles.around w.edge n x) (F := w.step) ?_
      (fun z _ => w.step_count z)).trans (Nat.mul_le_mul_right _ ih)
    intro y hy
    rw [mem_around,← relationBall_iff_reachWithin] at hy
    obtain ⟨z,hz,h⟩ := hy
    refine ⟨z,by rw [mem_around,← relationBall_iff_reachWithin]; exact hz,?_⟩
    simp only [step,mem_insert,mem_union,mem_filter,mem_univ,true_and]
    exact h

theorem near_size (x : E) : (LinearCycles.around w.edge 3 x).card ≤ 10^10 :=
  (w.ball_bound x 3).trans (by decide)

end Wiring

end LinearCycles.Tour
end
