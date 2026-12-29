module

public import LinearCycles.SampleAll
public import LinearCycles.BalanceInput

/-! The first sample after the four deletion rules. Every subcollection of the remaining colors respects the capacities and the residual site bound. Small further deletions preserve the cut and degree estimates. -/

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
variable {Y : Finset (Arc V)} {R₀ : Bool → Finset (Arc V)}

def permitted (Y : Finset (Arc V)) :=
  smallRemoval X (s.size^4) (slots s) G.decode (height s.size) (massScale γ₀ s.size)
    (arcRate γ₀ s.size) G.Z G.weight Y

structure FirstDraw (D₂ n : ℕ) (x : Draw X s.turn.Ω) (R₀ : Bool → Finset (Arc V)) : Prop where
  support : (independent G.law).mass x ≠ 0
  degrees : sparse G.Z (arcRate γ₀ s.size * massScale γ₀ s.size) x
  rows : ∀ j v, ¬ G.overloaded c j v x
  colored : ∀ d, ∀ j ∈ R₀ d, color X d j (choices x j)
  accepted : ∀ A ⊆ unionArcs R₀, G.Accepted c D₂ n x A
  checked : ∀ d, Checked X (s.size^4) (slots s) (height s.size) (massScale γ₀ s.size)
    (arcRate γ₀ s.size) G.Z G.weight G.decode (indicator (R₀ d))
  robust : ∀ Y, G.permitted Y →
    Sampled G.Z G.weight (massScale γ₀ s.size) (arcRate γ₀ s.size) (fun d => R₀ d \ Y)

theorem permitted_empty : G.permitted ∅ := by
  intro l
  have hp := G.scales.positive
  have ht (i j : V) : 0 ≤ G.weight i j :=
    weight_nonnegative G.frame.pr (by linarith [G.frame.small]) _ _ _
  simp only [indicator,notMem_empty,ite_false,sum_const_zero]
  apply div_nonneg _ (by norm_num)
  apply mul_nonneg hp.le
  rcases l with ⟨v|z,d⟩
  · exact sum_nonneg fun _ _ => ht _ _
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> first | exact ht _ _ | exact le_rfl

theorem sampled (h : G.FirstDraw c D₂ n x R₀) :
    Sampled G.Z G.weight (massScale γ₀ s.size) (arcRate γ₀ s.size) R₀ := by
  simpa using h.robust ∅ G.permitted_empty

include hs in
theorem retained_residual (hd : G.FirstDraw (turnCosts a h) D₂ n x R₀) (ha : A ⊆ unionArcs R₀) :
    Residual (turnCosts a h) ((G.firstGuard hg hr (turnCosts a h)).allSites x) (G.savedTurns x A) :=
  G.surviving_residual a h hg hr hs (hd.accepted A ha) hd.rows

end Network
end Selection

end LinearCycles.Pieces
end
