module

public import LinearCycles.SecondChoice

/-! Count even unused cells at a center by the product of the sizes of its two fibers. This polynomial bound is sufficient since the strong-site exponent is chosen much larger. -/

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
namespace Staged
open Equiv
variable {G hs} (m : G.Staged hs)
open Cascade
variable {q : Turn V} (j : V → Fin (options s.size))

def atStation (a : V) := univ.filter fun i : ↥m.table => station finish i = a

theorem station_count (a : V) : (m.atStation a).card ≤ (3*s.size^100)^2 := by
  have hb := G.offer_board (turnCosts hs.ready hs.stamps) m.wiring m.scales.partners m.first
  have hd := degree_nat (G.sampled _ m.first) G.scales.degree G.normalized
  rw [sq]
  refine le_trans ?_ (Nat.mul_le_mul (hd false a) (hd true a))
  rw [← card_product]
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro i hi
  have hx : finish i.val.1 = a := (mem_filter.mp hi).2
  have hy : start i.val.2 = finish i.val.1 := (mem_filter.mp (hb.valid i.property)).2
  exact mem_product.mpr ⟨mem_fiber.mpr hx,mem_fiber.mpr (hy.trans hx)⟩

def turnsAt (a : V) := (m.atStation a).biUnion m.book.allow

theorem turn_count (a : V) : (m.turnsAt a).card ≤ (3*s.size^100)^2 * 10^10 := by
  have he : ∑ i ∈ m.atStation a, (m.book.allow i).card ≤ ∑ _ ∈ m.atStation a, 10^10 :=
    sum_le_sum fun i _ => m.book.size i
  rw [sum_const,nsmul_eq_mul] at he
  exact card_biUnion_le.trans (he.trans (Nat.mul_le_mul_right _ (m.station_count a)))

end Staged


end Network
end Selection

end LinearCycles.Pieces
end
