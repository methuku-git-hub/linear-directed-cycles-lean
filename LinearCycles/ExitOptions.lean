module

public import LinearCycles.SampleWiring

/-! Reserve all turns obtained by moving an exit up to three edges. One forbidden turn excludes at most ten billion cells in its row. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable {src : E → V} {m : E → Prop} {x y : E} {v : V}
namespace Wiring
variable (w : Wiring src m)
variable (dst : E → V) {p q : Cell E} {A : Finset (Cell E)}

def options (p : Cell E) := (w.vicinity p.2).image fun x => (p.1,x)

theorem mem_options : q ∈ w.options p ↔ q.1 = p.1 ∧ q.2 ∈ w.vicinity p.2 := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨rfl,hx⟩
  rintro ⟨he,h⟩
  exact mem_image.mpr ⟨q.2,h,Prod.ext he.symm rfl⟩

theorem options_symm (h : q ∈ w.options p) : p ∈ w.options q := by
  obtain ⟨he,hh⟩ := w.mem_options.mp h
  exact w.mem_options.mpr ⟨he.symm,w.near_symm hh⟩

theorem option_size (p : Cell E) : (w.options p).card ≤ 10^10 :=
  card_image_le.trans (w.near_size _)

theorem own (p : Cell E) : p ∈ w.options p :=
  w.mem_options.mpr ⟨rfl,w.near_self _⟩

def allowedCells (A : Finset (Cell E)) := cells src dst \ A.biUnion w.options

theorem option_good (hp : p ∈ w.allowedCells dst A) (hq : q ∈ w.options p) :
    q ∈ cells src dst ∧ q ∉ A := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨he,hn⟩ := w.mem_options.mp hq
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,fun h => hb (mem_biUnion.mpr ⟨q,h,w.options_symm hq⟩)⟩
  rw [he,← w.near_source hn]
  exact (mem_filter.mp ha).2

theorem rejected (hp : p ∈ cells src dst \ w.allowedCells dst A) : ∃ q ∈ A, p ∈ w.options q := by
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact mem_biUnion.mp (by_contra fun h => hn (mem_sdiff.mpr ⟨hp,h⟩))

theorem rejected_row (x : E) :
    (row (cells src dst \ w.allowedCells dst A) x).card ≤ (row A x).card * 10^10 := by
  refine price _ (F := w.options) ?_ (fun p _ => w.option_size p)
  intro p hp
  obtain ⟨h,hx⟩ := mem_filter.mp hp
  obtain ⟨q,hq,hh⟩ := w.rejected dst h
  exact ⟨q,mem_filter.mpr ⟨hq,(w.mem_options.mp hh).1.symm.trans hx⟩,hh⟩

end Wiring

end LinearCycles.Tour
end
