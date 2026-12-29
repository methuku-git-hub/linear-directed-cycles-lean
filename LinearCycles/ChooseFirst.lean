module

public import LinearCycles.FirstDraw

/-! Existence of a first sample with all degree, deletion and residual guarantees. The choice can simultaneously pass additional local events under the displayed probability and counting conditions. -/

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
include hg hr hs ha htau hl hc hξ

theorem first_with_extra (F : Law.Family V (Outcome X s.turn.Ω))
    (hf : F.Bounds G.law X (s.size^4) location (6*height s.size) (8*height s.size))
    {Z : Draw X s.turn.Ω → Prop} (hZ : CanImpose G.law Z) :
    ∃ x R₀, G.FirstDraw (turnCosts a h) D₂ n x R₀ ∧ F.pass x ∧ Z x := by
  obtain ⟨x,hx,hb,hd,ho,hf'⟩ := G.draw_all_extra a h hg hr hs ha htau hc hξ hl F hf hZ
  let D := G.activeRules (turnCosts a h) D₂ n
  obtain ⟨w,hw,hu⟩ := G.remove (turnCosts a h) D₂ n hx
  let R₀ := surviving (color X) D.uses G.Z G.weight (choices x) w
  have hi (d) : R₀ d ⊆ D.survivors w :=
    fun b he => (D.survivors_iff w b).mpr (((survives D.uses (color X)).mp he).2)
  have hj : unionArcs R₀ ⊆ D.survivors w := union_subset (hi false) (hi true)
  have hk : D.rank (2*n+4) :=
    Rules.discard_rank _ _ (G.rules_rank (turnCosts a h) D₂ n)
  refine ⟨x,R₀,⟨hx,uncrowded hd,G.passes_rows a h hx ho,
    fun _ _ he => ((survives D.uses (color X)).mp he).1.2,fun _ hA => hu _ (hA.trans hj),?_,?_⟩,hf'⟩
  · intro d
    simpa only [remain,sdiff_empty,R₀,weight] using deletions_checked G.rates d D (hl.scales G.scales)
      (G.frame.intensity G.rates) hk hb hw G.permitted_empty
  exact fun Y hy => deletions_sampled G.rates D (hl.scales G.scales)
    (G.weighted hc hξ hl) G.frame.small (G.cover hξ hl)
    (G.frame.intensity G.rates) hk hb hw hy

theorem first_with (F : Law.Family V (Outcome X s.turn.Ω))
    (hf : F.Bounds G.law X (s.size^4) location (6*height s.size) (8*height s.size)) :
    ∃ x R₀, G.FirstDraw (turnCosts a h) D₂ n x R₀ ∧ F.pass x := by
  obtain ⟨x,R₀,ha,hb,_⟩ := G.first_with_extra a h hg hr hs ha htau hc hξ hl F hf (trivial_extra _)
  exact ⟨x,R₀,ha,hb⟩

theorem first_draw :
    ∃ x R₀, G.FirstDraw (turnCosts a h) D₂ n x R₀ := by
  obtain ⟨x,R₀,hh,_⟩ := G.first_with a h hg hr hs ha htau hc hξ hl G.degrees (G.degree_bounds hl)
  exact ⟨x,R₀,hh⟩

end Network
end Selection

end LinearCycles.Pieces
end
