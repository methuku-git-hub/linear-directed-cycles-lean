module

public import LinearCycles.UnfitCount
public import LinearCycles.FirstDraw
public import LinearCycles.BlockedCells

/-! On the supported first sample each arc has a bounded number of unfit partners in either role. -/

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
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1) (hr : ReserveScale s.size)
  (c : s.Costs)
open Allocation
variable {n : ℕ} {x : Draw X s.turn.Ω} {A : Finset (Arc V)}
variable (hs : ProductScale s.size D₂ n)
variable (ha : ArcBudget s.size) (htau : τ ≤ 1/10^40)
variable {R₀ : Bool → Finset (Arc V)} (w : ExitWiring R₀)
  (a₀ : PartnerScale s.size) (hd : G.FirstDraw c D₂ n x R₀)

def payment (x : Draw X s.turn.Ω) (q : Turn V) (v : V) :=
  Sampling.load G.Z G.weight G.T (fun z => c.F z v) x q

def unusable (x : Draw X s.turn.Ω) (A : Finset (Arc V)) :=
  unfit s.size A (G.payment c x) (fun q => broken G.Z G.weight G.T q x)

def blocked (x : Draw X s.turn.Ω) (R₀ : Bool → Finset (Arc V)) :=
  (cells (start (R := R₀)) finish).filter fun q => G.unusable c x (unionArcs R₀) (Tests.pair q)

def board (x : Draw X s.turn.Ω) (w : ExitWiring R₀) :=
  w.allowedCells finish (G.blocked c x R₀)

theorem payment_nn (x : Draw X s.turn.Ω) (q : Turn V) (v : V) : 0 ≤ G.payment c x q v :=
  load_nn (fun z => c.nn z v)

include G in
theorem degree_pos : 0 < degreeScale s.size := by
  have hu := G.normalized
  rwa [G.scales.degree] at hu

include a₀ hd
theorem few_unusable {j : Arc V} (hj : j ∈ unionArcs R₀) :
    (((touching (unionArcs R₀) j).filter (G.unusable c x (unionArcs R₀))).card:ℝ) ≤
      degreeScale s.size/10^14 := by
  have hp := hd.accepted _ (Subset.refl _)
  exact count_unfit a₀ (G.payment_nn c x) (fun q => broken_nn _ _ _ q x)
    (G.surviving_failures c hp hj) (incident_burden G.degree_pos.ne' (G.payment_nn c x)
      (G.surviving_contacts c hp hj))

theorem few_blocked (i : Active R₀) {Q : Finset (Cell (Active R₀))}
    (hq : ∀ q ∈ Q, q ∈ G.blocked c x R₀ ∧ (q.1 = i ∨ q.2 = i)) :
    (Q.card:ℝ) ≤ degreeScale s.size/10^14 := by
  refine (Nat.cast_le.mpr ?_).trans (G.few_unusable c a₀ hd i.property)
  refine card_le_card_of_injOn Tests.pair ?_ (forget_inj _).injOn
  intro q hq'
  obtain ⟨hb,he⟩ := hq q hq'
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,(mem_filter.mp hb).2⟩
  · exact (ends_pair _ _).mpr (he.imp (fun h => congrArg Subtype.val h.symm)
      (fun h => congrArg Subtype.val h.symm))
  intro j hj
  rcases (ends_pair _ _).mp hj with h|h
  · rw [h]; exact q.1.property
  rw [h]; exact q.2.property

end Network
end Selection

end LinearCycles.Pieces
end
