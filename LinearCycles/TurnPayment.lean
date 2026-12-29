module

public import LinearCycles.ConstituentLoad

/-! The union of fixed and reserved sites is paid by the sum of the individual charges. The eighteen possible constituents have expected total cost at most twelve times the common bound. -/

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
variable {s}
namespace TurnPrices
variable (c : s.TurnPrices) (v : V)

def payment (z : s.turn.Ω) (v : V) := s.turn.cost (fun u => c.fee u v) z
def fixedSet (z : s.turn.Ω) :=
  univ.biUnion fun i => c.fixed ((s.turn.parts z).get i)

theorem mem_fixed (z : s.turn.Ω) :
    v ∈ c.fixedSet z ↔ ∃ u ∈ s.turn.parts z, v ∈ c.fixed u := by
  simp only [fixedSet,mem_biUnion,mem_univ,true_and,List.mem_iff_get]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,⟨i,rfl⟩,hi⟩
  rintro ⟨_,⟨i,rfl⟩,hi⟩
  exact ⟨i,hi⟩

theorem positive (z : s.turn.Ω) (v : V) : 0 ≤ c.payment z v :=
  s.turn.cost_nn (fun y => c.nn y v) z

theorem pays (z : s.turn.Ω) (v : V) (hv : v ∈ c.fixedSet z) : 1 ≤ c.payment z v := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  rw [payment,← Itinerary.entry_sum]
  exact (c.covers _ _ hi).trans (single_le_sum (fun _ _ => c.nn _ _) (mem_univ i))

theorem total_payment (z : s.turn.Ω) : ∑ v, c.payment z v ≤ 18*partCap s.size := by
  simp only [payment,← Itinerary.entry_sum]
  rw [sum_comm]
  refine (sum_le_sum fun i _ => c.total _).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.turn_width z) (by unfold partCap; positivity)

theorem fixed_card (z : s.turn.Ω) : ((c.fixedSet z).card:ℝ) ≤ 18*partCap s.size := by
  refine le_trans ?_ (c.total_payment z)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (c.fixedSet z))
    (fun v _ _ => c.positive z v))
  simpa using (sum_le_sum fun v hv => c.pays z v hv)

theorem mean_payment : s.turn.paths.bill (fun z => c.payment z v) ≤ 12*partCap s.size := by
  let f := fun z => c.fee z v
  let D := Itinerary.first s.chosen s.drawCut
  let t := s.drawCut ⟨s.idx,s.chosen.selected⟩
  have hf : ∀ z, 0 ≤ f z := fun z => c.nn z v
  have hD : D.bill f ≤ partCap s.size := Itinerary.choose_bill s.drawCut
    (Itinerary.rate s.chosen) (normalize_sum s.chosen.mass_pos) (c.cut_mean v)
  have ht : t.bill f ≤ partCap s.size := c.cut_mean v _
  have h₁ := (D.append t).append_bill s.drawTail hf
  have h₂ : s.drawTail.bill f ≤ partCap s.size := c.tail_mean v
  refine (s.walk.passage_bill hf).trans ?_
  change 4*((D.append t).append s.drawTail).bill f ≤ _
  linarith only [hD,ht,h₁,h₂,D.append_bill t hf]

end TurnPrices
end Selection

end LinearCycles.Pieces
end
