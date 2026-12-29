module

public import LinearCycles.JoinSelection
public import LinearCycles.TourRoot

/-! Consecutive turns in the auxiliary tour are represented by distinct triples in the original experiment, including across the cyclic join. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
namespace Network
open Filter Law
variable (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀)
open Encounters Staged
variable {J₀ : ℕ} {M ω t : ℝ} (hg : γ₀ ≤ 1) (ht' : MomentRate α M ω u C t)
    (he : Exponents J₀ d D₂ F₀)
namespace PairedTour
variable {G hs hg ht'} {c₀ : ℝ} (p : G.PairedTour hs hg ht' d J₀ c₀)
open Sites Allocation
variable {i j : p.slots} {v : V}
variable (F : s.turn.Ω → s.turn.Ω → ℝ) (hF : ∀ y z, 0 ≤ F y z)

theorem four (hc : Connected X) (hξ : 3*ξ ≤ τ^4) : 4 ≤ p.size := by
  have hn : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨⟨e⟩,inferInstance⟩
  have hh := tour_order_bound (G.weighted hc hξ hs.lists) hn G.frame.small
    (zero_lt_one.trans_le G.scales.center) G.scales.positive (by
      rw [G.scales.degree]
      exact le_trans (by norm_num) p.draws.data.scales.partners.large)
  exact_mod_cast hh.trans p.bounds.1

def succSlot (i : p.slots) := finRotate p.size i
def outerArcs (i : p.slots) := (p.arc i,p.arc (p.succSlot (p.succSlot i)))

theorem middle_arc (i : p.slots) :
    middleArc (p.arc i) (p.arc (p.succSlot (p.succSlot i))) = p.arc (p.succSlot i) :=
  Prod.ext (p.continuous i).symm (p.continuous (p.succSlot i))

theorem arc_at (i : p.slots) : p.arc i ∈ G.Z ×ˢ G.Z :=
  mem_product.mpr ((mem_arcs _).mp (active_pair (p.original i)).1.1).1

theorem distinct_outer (hn : 4 ≤ p.size) (i : p.slots) :
    p.arc i ≠ p.arc (p.succSlot (p.succSlot i)) := by
  have : NeZero p.size := ⟨by omega⟩
  intro he
  have hi : i = p.succSlot (p.succSlot i) := p.unique_arc he
  rw [succSlot,succSlot,finRotate_apply,finRotate_apply,add_assoc] at hi
  have hz : (1:Fin p.size) + 1 = 0 := add_left_cancel (hi.symm.trans (add_zero i).symm)
  have hu := congrArg Fin.val hz
  rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < p.size),Fin.val_zero,
    Nat.mod_eq_of_lt (by omega : 1+1 < p.size)] at hu
  omega

def nextCost := ∑ i, F (p.record i) (p.record (p.succSlot i))

theorem next_cost (hn : 4 ≤ p.size) (i : p.slots) :
    chargeJoin F G.Z G.weight G.T (p.outerArcs i).1 (p.outerArcs i).2 p.draws.data.x =
      F (p.record i) (p.record (p.succSlot i)) := by
  refine charge_join_eq F (p.distinct_outer hn i) ?_ ?_
  · simp only [outerArcs,p.middle_arc]
    exact p.original i
  simp only [outerArcs,p.middle_arc]
  exact p.original (p.succSlot i)

include hF in
theorem next_total (hn : 4 ≤ p.size) :
    p.nextCost F ≤ totalJoin F G.Z G.weight G.T p.draws.data.x := by
  have hi : Function.Injective p.outerArcs :=
    fun _ _ h => p.unique_arc (congrArg Prod.fst h)
  have hs : univ.image p.outerArcs ⊆ chains G.Z :=
    image_subset_iff.mpr fun i _ => mem_product.mpr ⟨p.arc_at _,p.arc_at _⟩
  unfold totalJoin
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => charge_join_nonneg F hF _ _ _))
  rw [sum_image hi.injOn]
  exact (sum_congr rfl fun i _ => (p.next_cost F hn i).symm).le

end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
