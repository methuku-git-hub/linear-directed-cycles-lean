module

public import LinearCycles.AfterDraws

/-! The pre-matching pair bound applies at once to every pair of vertices, including a pair with equal entries. Pairs outside the local ball have zero weight. -/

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
namespace CheckedDraws
variable {G hs hg ht'} (m : G.CheckedDraws hs hg ht' d J₀)
    {I : Type} {U : Finset I} {z : I → V} {r : ℝ}

def offered (v w : V) :=
  ∑ k : s.Keys v d, m.pairValue v w (s.coreOf v d k) *
    Sampling.permitted m.data.frozen m.data.book.allow m.data.y k

include he in
theorem offered_bound {w : V} (hr : 0 ≤ r) (hdist : best (walkMetric ht e s.p s.w) v w ≤ exp (-r)) :
    m.offered v w / offerSize s.size ≤ pairCoefficient u C α γ₀ r + Sites.cutoff s.size (5*J₀) := by
  by_cases hw : w ∈ s.nearSites v
  · have hp := G.initial_pass (pairTest_nn v w) hs.ready ht' (s.no_visits ht'.nonneg)
      (pair_le_exp ht'.pos.le v w ω ∅ (fun _ : Unit => e)) hg hs.reserve hs.stamps m.first
      he m.order m.data.first.support m.data.sparse_first ((m.before v).2.2 w hw)
    have hc := bundle_count m.data.wiring m.data.table
    have hl := G.offered_transfer m.data.frozen m.data.book.allow (G.saved _ _) hc v d
    have hq := G.later_pass (pairTest_nn v w) hs.ready ht' (s.no_visits ht'.nonneg)
      (pair_le_exp ht'.pos.le v w ω ∅ (fun _ : Unit => e)) hg hs.reserve hs.stamps m.first
      he m.second ((m.before v).2.2 w hw) hl (by norm_num) G.cost_le hp le_rfl
      m.data.first.support m.data.positive (G.offered_forecast _ _ m.data.book.size v d _ _ _)
      ((m.later v).2.2 w hw)
    exact G.offered_pair m.first he m.second m.data.frozen m.data.book.allow
      (G.saved _ _) hc hr hdist hp hq
  have hz (b : s.Core) : m.pairValue v w b = 0 := not_ne_iff.mp (mt m.local_pair hw)
  simp only [offered,hz,zero_mul,sum_const_zero,zero_div]
  have hf : 0 ≤ Selection.factor u C α r := factor_nn s.longest.plan.wide.alpha
  have hp := G.scales.pos
  unfold pairCoefficient Sites.cutoff
  positivity

end CheckedDraws

end Network
end Selection

end LinearCycles.Pieces
end
