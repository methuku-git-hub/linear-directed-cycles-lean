module

public import LinearCycles.ChooseFirst

/-! Collect the eventual hypotheses for choosing the arc sample. The tuple length uses the fixed site cutoff exponent. -/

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
open Law Filter

structure Setup (s : Selection ht e α ε C B u) (γ γ₀ : ℝ) (D₂ F₀ : ℕ) : Prop where
  ready : s.Ready D₂ F₀
  stamps : StampScale s.p.radius s.size
  reserve : ReserveScale s.size
  products : ProductScale s.size D₂ (tupleOrder D₂)
  budget : ArcBudget s.size
  lists : ListHeight γ γ₀ s.size (tupleOrder D₂)

theorem setup_large (hα : 0 < α) (hγ : 0 < γ) (γ₀ : ℝ) (u C F₀ : ℕ) (hd : 2 ≤ D₂) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (X : Digraph V) (e : V) (ht : VertexTransitive X)
      (s : Selection ht e α ε C B u), N ≤ s.size → s.Setup γ γ₀ D₂ F₀ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((((core_scale hα (u^60) u C F₀ hd).and (stamp_scale (u^60))).and reserve_scale).and
      (product_scale D₂)).and (arc_budget.and (list_height (γ₀ := γ₀) hγ (tupleOrder D₂))))
  refine ⟨N,?_⟩
  intro V _ X e ht s hh
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅,h₆⟩ := hN s.size hh
  refine ⟨?_,?_,h₃,h₄,h₅,h₆⟩
  · unfold Ready
    rwa [s.longest.plan.radius]
  rwa [s.longest.plan.radius]

namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀) (hc : Connected X)
  (hg : γ₀ ≤ 1) (htau : τ ≤ 1/10^40) (hξ : 3*ξ ≤ τ^4)

abbrev prepared (hs : s.Setup γ γ₀ D₂ F₀) :=
  G.FirstDraw (turnCosts hs.ready hs.stamps) D₂ (tupleOrder D₂)

include hc hg htau hξ

theorem choose_prepared : ∃ x R₀, G.prepared hs x R₀ :=
  G.first_draw hs.ready hs.stamps hg hs.reserve hs.products hs.budget htau hc hξ hs.lists

theorem choose_with_extra (F : Law.Family V (Outcome X s.turn.Ω))
    (hf : F.Bounds G.law X (s.size^4) location (6*height s.size) (8*height s.size))
    {Z : Draw X s.turn.Ω → Prop} (hZ : CanImpose G.law Z) :
    ∃ x R₀, G.prepared hs x R₀ ∧ F.pass x ∧ Z x :=
  G.first_with_extra hs.ready hs.stamps hg hs.reserve hs.products hs.budget htau hc hξ hs.lists F hf hZ

theorem choose_with (F : Law.Family V (Outcome X s.turn.Ω))
    (hf : F.Bounds G.law X (s.size^4) location (6*height s.size) (8*height s.size)) :
    ∃ x R₀, G.prepared hs x R₀ ∧ F.pass x := by
  obtain ⟨x,R₀,ha,hb,_⟩ := G.choose_with_extra hs hc hg htau hξ F hf (trivial_extra _)
  exact ⟨x,R₀,ha,hb⟩

end Network
end Selection

end LinearCycles.Pieces
end
