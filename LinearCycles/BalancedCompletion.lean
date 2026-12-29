module

public import LinearCycles.ArcTotal
public import LinearCycles.OldArcs
public import LinearCycles.ManyMatchings

/-! Apply exact balancing after deletion, then return the resulting connected balanced graph to the original arc type, with both size bounds. -/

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
variable [Fintype V] {X : Digraph V} {r : ℕ} {τ : ℝ}

structure Completion (S T : Finset (Active R)) (p : ℝ) : Prop where
  retained : Retains S T must
  equal : EqualSides start finish T
  crosses : Crosses (corestrict start T) (corestrict finish T)
  lower : p * Nat.card V / 2 ≤ (Fintype.card ↥T:ℝ)
  upper : (Fintype.card ↥T:ℝ) ≤ 3 * p * Nat.card V

theorem completion_exists (hd : Sampled Z W B p (afterLoss S))
    (net : Network X r τ B Z W) (hτ : τ ≤ 1/10^6) (hb : 0 < B) (hp : 0 < p) :
    ∃ T, Completion S T p := by
  obtain ⟨A,ha,he,_⟩ := exact_balance _ _ _ (balance_input hd)
  let T := A.image (oldArc S)
  have ht := retained_of_image S ha
  have ht' : Fintype.card ↥T = A.card := by
    rw [Fintype.card_coe,card_image_of_injective _ (oldArc_inj S)]
  refine ⟨T,ht,?_,?_,?_,?_⟩
  · intro v
    unfold T
    rw [old_side,old_side]
    exact (he v).symm
  · rintro U ⟨i,hi⟩ ⟨j,hj⟩
    obtain ⟨x,_,hx⟩ := mem_image.mp i.property
    obtain ⟨y,_,hy⟩ := mem_image.mp j.property
    have hu : start x ∈ U := by
      change start (oldArc S x) ∈ U
      rw [hx]
      exact hi
    have hv : start y ∉ U := by
      change start (oldArc S y) ∉ U
      rw [hy]
      exact hj
    obtain ⟨k,hk,hl,hm⟩ := mandatory_cross hd net hb hp U ⟨x,hu⟩ ⟨y,hv⟩
    exact ⟨⟨oldArc S k,mem_image_of_mem _ (ha k hm)⟩,hk,hl⟩
  · rw [ht']
    refine (many_mandatory hd net hτ hp hb).trans (Nat.cast_le.mpr ?_)
    rw [← mandatory_card]
    exact card_le_card fun i hi => ha i (mem_filter.mp hi).2
  rw [ht']
  exact (Nat.cast_le.mpr (card_le_univ A)).trans (active_upper hd net hτ hb hp)

end LinearCycles.Tests
end
