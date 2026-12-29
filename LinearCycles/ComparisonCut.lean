module

public import LinearCycles.SoftOmission
public import LinearCycles.ComparisonLists

/-! A single local representative controls the overlap against every short list whose sites are separated from the omitted entries. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Tests Guards Encounters
variable {W : Kernel V} {I I' : Type} {U : Finset I} {z : I → V} {M ω t : ℝ}
  {N : ℕ} {Y : Finset V} {v : V}

theorem comparison_cut (hω : 0 < ω) (hn : 1 ≤ (N:ℝ))
    (h : LinearVisits W U z M) (hu : U.card ≤ N^2) (Y : Finset V) :
    ∃ A ∈ comparisons W M N Y, ∀ (S : Finset I') (y : I' → V), S.card ≤ N^2 →
      (∀ i ∈ U, z i ∉ Y → ∀ j ∈ S, best W (z i) (y j) < exp (-(N:ℝ))) →
      overlapSum W ω U z S y ≤ overlapSum W ω A Prod.snd S y + softCost ω := by
  let L := U.filter fun i => z i ∈ Y
  have hl : L ⊆ U := filter_subset _ _
  have hv : LinearVisits W L z M := fun v r hr =>
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hl))).trans (h v r hr)
  obtain ⟨A,ha,he⟩ := encode_comparison (ω := ω) hv ((card_le_card hl).trans hu)
    (Y := Y) fun _ hi => (mem_filter.mp hi).2
  refine ⟨A,ha,fun S y hs hf => ?_⟩
  have ho := omitted_sum (U := U \ L) (z := z) (W := W) (y := y) hω hn
    ((card_le_card sdiff_subset).trans hu) hs fun i hi =>
      hf i (mem_sdiff.mp hi).1 (fun hi' => (mem_sdiff.mp hi).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hi'⟩))
  refine le_trans ?_ (add_le_add_right ho _)
  unfold overlapSum
  rw [← Finset.sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [he,add_comm]
  exact (sum_sdiff hl).symm.le

end LinearCycles.Pieces
end
