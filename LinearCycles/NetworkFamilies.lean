module

public import LinearCycles.NetworkLists

/-! Bounds for the three families of tests on the independent arc and turn coordinates. The same underlying geometry controls all three. -/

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
open Law Region
variable (hc : Connected X) (hξ : 3*ξ ≤ τ^4)
  (hl : ListHeight γ γ₀ s.size n)

def rows :=
  groupAt (nearby s) (fun v j => G.overloaded c j v)

def degrees : Law.Family V (Outcome X s.turn.Ω) :=
  atPoints (crowded G.Z (arcRate γ₀ s.size * massScale γ₀ s.size))

def balances (D₂ n : ℕ) :=
  listTests G.rates (G.activeRules c D₂ n) (s.size^4) (slots s) (2*n+4) G.decode
    (height s.size) (massScale γ₀ s.size) G.Z G.weight

include hl in
theorem rows_bounds :
    (G.rows (turnCosts a h)).Bounds G.law X (s.size^4) location (6*height s.size)
      (8*height s.size) := by
  refine group_bounds _ _ _ (by linarith [hl.big]) G.volume_estimate
    (fun v j _ => G.overload_reads a h j v)
    (fun v j _ => G.overload_risk a h j v) ?_ hl.margin
  intro v
  rw [nearby,card_product,Nat.cast_mul,two_mul,exp_add]
  exact mul_self_le_mul_self (by positivity) (G.volume_estimate v)

include hl in
theorem degree_bounds :
    G.degrees.Bounds G.law X (s.size^4) location (6*height s.size) (8*height s.size) :=
  Sampling.degree_bounds s.turn.paths G.frame G.rates (hl.scales G.scales) G.volume_estimate

include hg hr hs ha htau hl hc hξ in
theorem balance_bounds :
    (G.balances (turnCosts a h) D₂ n).Bounds G.law X (s.size^4) location (6*height s.size)
      (8*height s.size) := by
  refine list_bounds s.turn.paths G.rates _ (hl.scales G.scales) (G.weighted hc hξ hl)
    G.frame.small (G.cover hξ hl) G.volume_estimate ?_ (G.rules_short a h n)
    (G.frame.intensity G.rates) ?_
  · exact Rules.discard_reads _ _ (G.rules_read _ _ _)
  intro b
  exact (Rules.discard_expected _ _ b).trans_le (G.rules_budget hg hr _ hs ha htau b)

end Network
end Selection

end LinearCycles.Pieces
end
