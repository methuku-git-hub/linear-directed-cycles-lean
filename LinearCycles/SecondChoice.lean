module

public import LinearCycles.PolicyChoice

/-! Keep the entire first experiment and wiring fixed when imposing the second collection of local tests. All the matching conclusions continue to hold for the new activation. -/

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
open Region

theorem reselect (hc : Connected X) (hξ : 3*ξ ≤ τ^4)
    {l : ℕ} (hl : l ≤ 100) (P : V → (↥m.table → Bool) → Prop)
    (hp : ∀ v, Reliable (G.offerLaw _) (m.stations v) (Guards.allowance s.size l) (P v)) :
    ∃ y : ↥m.table → Bool, (independent (G.offerLaw _)).mass y ≠ 0 ∧
      Nonempty (G.Assigned hs.ready hs.stamps m.wiring hs.products m.first y) ∧ ∀ v, P v y := by
  let F := atPoints (fun v y => ¬P v y)
  have hf : F.Bounds (G.offerLaw _) X (2*s.size^4) (Cascade.station finish) (6*height s.size)
      ((s.size:ℝ)^19) :=
    point_bounds _ _ (by unfold height; positivity) G.double_ball
      (fun v x y hx hy he => not_congr ((hp v).reads x y hx hy he))
      (fun v => (hp v).risk.trans (exp_le_exp.mpr (neg_le_neg (budget_left G.scales.large hl))))
  obtain ⟨y,hy,hf',h₀⟩ := G.second_with hs.ready hs.stamps hs.products m.wiring
    m.scales.partners m.first m.scales.orders m.scales.witnesses hc hξ hs.lists F hf
  exact ⟨y,hy,h₀,fun v => not_not.mp (hf' v)⟩

theorem sparse_first : sparse G.Z (degreeScale s.size) m.x := by
  rw [← G.scales.degree]
  exact m.first.degrees

end Staged


end Network
end Selection

end LinearCycles.Pieces
end
