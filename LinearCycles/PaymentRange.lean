module

public import LinearCycles.TurnRange
public import LinearCycles.RecordSupport
public import LinearCycles.TurnSurvivors

/-! A nonzero payment on a supported turn puts both arc tails near its site. The same bound applies to a watch set defined by conditional expectation. -/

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
variable {q : Turn V} {j : Arc V} {z : s.turn.Ω}
  (hx : (Law.independent G.law).mass x ≠ 0)

include hx

theorem record_range (hz : Sampling.record G.Z G.weight G.T q x = some z) (hj : j ∈ ends q) :
    ReachWithin (undirected X) (3*s.size^4) j.1 (Tests.endpoint q.1 (choices x q.1)) := by
  obtain ⟨hl,hf,_⟩ := active_pair hz
  have hh := Sampling.joint_support s.turn.paths G.rates hx hf
  rcases (ends_pair _ _).mp hj with rfl|rfl
  · exact G.frame.joint_loc hh
  rw [hl.2.2.1]
  exact reverse_underlying (G.frame.span.Q.under _ _ (G.frame.joint_bound hh).2.2)

theorem charged_near (hv : G.revenue (turnCosts a h) v q x ≠ 0) (hj : j ∈ ends q) :
    ReachWithin (undirected X) (15*s.size^4) j.1 v := by
  obtain ⟨z,hz,hv'⟩ := load_witness hv
  have hu := (record_support s.turn.paths G.rates G.frame G.exclude x hx hz).2
  exact ((G.record_range hx hz hj).trans (cost_range a h hu.ne' hv')).mono (by omega)

theorem all_near (hv : G.allFees (turnCosts a h) q v x ≠ 0) (hj : j ∈ ends q) :
    ReachWithin (undirected X) (15*s.size^4) j.1 v :=
  G.charged_near a h hx (div_ne_zero_iff.mp hv).1 hj

theorem fees_near (hv : G.fees (turnCosts a h) q v x ≠ 0) (hj : j ∈ ends q) :
    ReachWithin (undirected X) (15*s.size^4) j.1 v := by
  unfold fees Sampling.thin at hv
  split at hv
  · contradiction
  exact G.charged_near a h hx (div_ne_zero_iff.mp hv).1 hj

theorem flagged_near (hv : v ∈ G.flagged (turnCosts a h) j (choices x j)) :
    ReachWithin (undirected X) (15*s.size^4) j.1 v := by
  rw [flagged,mem_watch] at hv
  have hh : 0 ≤ watchCut s.size := by unfold watchCut; positivity
  have hu := (div_ne_zero_iff.mp (ne_of_gt (hh.trans_lt hv))).1
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hu
  obtain ⟨q,hq,hq'⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hy)
  have hy' := conditional_support s.turn.paths G.rates hx (left_ne_zero_of_mul hy)
  exact G.charged_near a h hy' hq' (mem_filter.mp hq).2

end Network
end Selection

end LinearCycles.Pieces
end
