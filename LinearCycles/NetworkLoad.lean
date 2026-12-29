module

public import LinearCycles.ChargeFloor

/-! At one site the expected charge per unit degree is at most the negative 0.98 power. The watch set has size at most the 0.1 power and each site has aggregate flag probability at most the negative 0.89 power. -/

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

def revenue (v : V) (q : Turn V) (x : Draw X s.turn.Ω) :=
  load G.Z G.weight G.T (fun z => c.F z v) x q

include G hg hr in
theorem site_cost (v : V) : (∑ q, (Law.independent G.law).mean (G.revenue c v q)) /
    degreeScale s.size ≤ rawCap s.size := by
  rw [← G.scales.degree]
  refine (sample_charge s.turn.paths G.frame G.exclude G.rates (fun z => c.nn z v)).trans ?_
  refine le_trans ?_ hr.raw
  have hu : arcRate γ₀ s.size ≤ (1/s.size:ℝ) :=
    div_le_div_of_nonneg_right hg (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (c.mean v) (by have := G.scales.positive; positivity :
    0 ≤ 64*arcRate γ₀ s.size)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num))
    (by unfold turnCap; positivity)

def flagged (b : Arc V) :=
  Sampling.watch s.turn.paths G.rates G.Z G.weight G.T c.F (arcRate γ₀ s.size*massScale γ₀ s.size)
    (watchCut s.size) b

include hr in
theorem flagged_size (b : Arc V) (u : Choice X) :
    ((G.flagged c b u).card:ℝ) ≤ watchCap s.size :=
  le_of_mul_le_mul_right ((Sampling.watch_card (θ := watchCut s.size) s.turn.paths G.weight G.frame G.rates G.at_least
    (by unfold turnCap; positivity) c.nn c.total b u).trans hr.card)
    (by have := hr.pos; unfold watchCut; positivity)

include hr hg in
theorem flagged_site (v : V) :
    ∑ b, (arcLaw X G.rates b).prob (fun u => v ∈ G.flagged c b u) ≤ firstRate s.size :=
  le_of_mul_le_mul_left ((Sampling.watch_site (θ := watchCut s.size) s.turn.paths G.frame G.rates G.exclude c.nn v).trans
    (hr.arc_site hg (c.mean v) G.scales.pos.le)) (by have := hr.pos; unfold watchCut; positivity)

theorem first_all (x : Draw X s.turn.Ω) (v : V) :
    v ∈ (G.firstGuard hg hr c).allSites x ↔ ∃ b, v ∈ G.flagged c b (choices x b) := by
  rw [Experiment.mem_all]
  constructor
  · rintro ⟨b|q,hb⟩
    · exact ⟨b,hb⟩
    · exact (notMem_empty v hb).elim
  rintro ⟨b,hb⟩
  exact ⟨.inl b,hb⟩

end Network
end Selection

end LinearCycles.Pieces
end
