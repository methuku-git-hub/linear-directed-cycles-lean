module

public import LinearCycles.ArcLists

/-! Each deletion test examines arcs close to one another. Thus all
variables needed for a list lie within 50r of its locations. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Region Kernel
open scoped Classical

variable {V : Type} [Fintype V] {F r : ℕ} {X : Digraph V}
  {Z : Finset V} {A : Finset (Label V F)}
open Allocation
variable {W : Kernel V} {L B τ : ℝ} {D : Record.Decoder V}
  {I : Type} [Fintype I] (U : I → Finset (Arc V))

def Short (X : Digraph V) (r : ℕ) (U : I → Finset (Arc V)) :=
  ∀ i, ∀ e ∈ U i, ∀ f ∈ U i, ReachWithin (undirected X) (40*r) e.1 f.1


theorem tail_near (hg : Span X (6*r) W) (l : Test Z A) (e : Arc V)
    (he : e ∈ mask X r D L W l) : Near X (10*r) (places l) e.1 := by
  rcases l with ⟨v|a,d⟩
  · change e ∈ node Z W v.val d at he
    obtain ⟨he,hh⟩ := (mem_line _ e).mp he
    have ht := hg.under e.1 e.2 ((mem_arcs e).mp he).2
    refine ⟨v.val,mem_singleton_self _,?_⟩
    split at hh
    · rw [hh]; exact .refl _ _
    rw [hh] at ht
    exact (reverse_underlying ht).mono (by omega)
  change e ∈ piece X r D L Z W a.val d at he
  exact ((mem_line _ e).mp he).2.1

theorem support_near (hs : Short X r U) (hg : Span X (6*r) W)
    (l : Test Z A) (e : Arc V) (he : e ∈ scope (mask X r D L W l) U) :
    Near X (50*r) (places l) e.1 := by
  rcases mem_union.mp he with he|he
  · exact (tail_near hg l e he).mono (by omega)
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he
  have hx := (mem_filter.mp hi).2
  obtain ⟨f,hf,he'⟩ := exists_ne_zero_of_sum_ne_zero hx
  have hf' : f ∈ mask X r D L W l := by
    by_contra hn
    exact he' (ite_eq_right hn)
  exact (tail_near hg l f hf').chain (hs i f hf e hei) (by omega)

theorem scope_disjoint (hs : Short X r U) (hg : Span X (6*r) W)
    (D : Record.Decoder V) (L : ℝ)
    (i j : Test Z A) (h : ∀ v ∈ places i, j ∉ nearTests X r Z A v) :
    Disjoint (scope (mask X r D L W i) U) (scope (mask X r D L W j) U) := by
  apply disjoint_left.mpr
  intro e hi hj
  obtain ⟨v,hv,he⟩ := support_near U hs hg i e hi
  obtain ⟨w,hw,he'⟩ := support_near U hs hg j e hj
  exact h v hv (mem_filter.mpr ⟨mem_univ _,w,hw,
    (he'.trans (reverse_underlying he)).mono (by omega)⟩)

end LinearCycles.Tests
end
