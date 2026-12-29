module

public import LinearCycles.MatchedSample
public import LinearCycles.LocalMatching
public import LinearCycles.OfferBundles

/-! For every choice of a matching at each center there is a single Euler tour whose turns are eligible under these choices. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Equiv DirectedCycles
open scoped Classical

open Kernel Allocation Tour
variable {V : Type} {Z : Finset V} {W : Kernel V}
  {p B : ℝ} {R : Bool → Finset (Arc V)} (s : Sampled Z W B p R)

open Cascade
variable {K : ℝ} {w : ExitWiring R} {P L : Finset (Cell (Active R))}
  (a : Matched R w P p K)
  (d : V → Fin ⌊K/100⌋₊)

namespace Matched

def selected (L : Finset (Cell (Active R))) :=
  univ.filter fun i : ↥L => i.val ∈ played a.kept (a.choices.blend a.valid d)

theorem selected_sub (L : Finset (Cell (Active R))) (i : ↥L) (hi : i ∈ a.selected d L) :
    i.val ∈ P := by
  obtain ⟨x,hx⟩ := mem_played.mp (mem_filter.mp hi).2
  rw [← hx]
  exact a.choices.blend_uses a.valid d x

theorem selected_iff {i : ↥L} :
    i ∈ a.selected d L ↔ i.val ∈ played a.kept (a.choices.perm (d (finish i.val.1))) := by
  simp only [selected,mem_filter,mem_univ,true_and,a.choices.chosen_iff]

theorem one_index (i : ↥L) :
    (univ.filter fun j => i.val ∈ played a.kept (a.choices.perm j)).card ≤ 1 := by
  exact card_le_one.mpr fun _ h _ h' =>
    a.choices.unique (mem_filter.mp h).2 (mem_filter.mp h').2

theorem tour (hl : P ⊆ L) (hn : 2 ≤ p * Nat.card V / 2) :
    ∃ e : Fin (Fintype.card ↥a.kept) ≃ ↥a.kept, ∀ i,
      start (e (finRotate _ i)).val = finish (e i).val ∧
      Tests.pair ((e i).val,(e (finRotate _ i)).val) ∈
        (a.selected d L).biUnion (bundles w L) := by
  let f := a.choices.blend a.valid d
  have hf : Uses P a.kept f := a.choices.blend_uses a.valid d
  have hn' : 2 ≤ Fintype.card ↥a.kept := by exact_mod_cast hn.trans a.completion.lower
  obtain ⟨e,he⟩ := w.tour a.stable finish a.completion.crosses hn' f
    (fun x => (mem_filter.mp (a.valid (hf x))).2)
  refine ⟨e,fun i => ⟨(he i).1,?_⟩⟩
  let j : ↥L := ⟨_,hl (hf (e i))⟩
  exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,mem_played.mpr ⟨e i,rfl⟩⟩,
    (bundle_pair w).mpr (w.mem_options.mpr ⟨rfl,(he i).2⟩)⟩

end Matched

end LinearCycles.Tests
end
