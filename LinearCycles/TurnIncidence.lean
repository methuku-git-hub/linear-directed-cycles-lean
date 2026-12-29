module

public import LinearCycles.GuardedRisk
public import LinearCycles.ArcBudget
public import LinearCycles.FlagCost
public import LinearCycles.FullPayment
public import LinearCycles.BrokenTurns

/-! Three additional costs at the sampling scale. Use the full pair charge as an upper bound for its truncation, and count intersecting watch sets with multiplicity. -/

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

def allFees := unfiltered (X := X) G.Z G.weight G.T c.F (degreeScale s.size)

def contact := productTest ends (G.allFees c) 1 4 (pairCap s.size)

def collision := productTest (fun i => {i}) (flags (A := s.turn.Ω) (G.flagged c)) 1 4 (1/10)

def failureCost (q : Turn V) (x : Draw X s.turn.Ω) :=
  broken G.Z G.weight G.T q x / (degreeScale s.size/10^28)

theorem absent (b : Arc V) : G.flagged c b none = ∅ := by
  ext v
  have hn : 0 ≤ watchCut s.size := by unfold watchCut; positivity
  simp [flagged,mem_watch,influence_zero,not_lt.mpr hn]

include ha hg hr
theorem collision_risk (b : Arc V) :
    through (footprint (fun i => {i}))
      (fun t => (Law.independent G.law).mean (G.collision c t)) b ≤ G.frequency b/10^7 :=
  (flags_risk s.turn.paths G.rates (G.flagged c)
    (by unfold firstRate; positivity) (by unfold watchCap; positivity)
    (G.absent c) (G.flagged_size hr c) (G.flagged_site hg hr c) b).trans (ha.flag_rate (G.freq_nn b))

theorem contact_risk (b : Arc V) :
    through (footprint ends)
      (fun t => (Law.independent G.law).mean (G.contact c t)) b ≤ G.frequency b/10^7 := by
  have hp := ha.pos
  have hd : 0 < degreeScale s.size := by unfold degreeScale; positivity
  refine le_trans ?_ (ha.contact_rate (G.freq_nn b))
  refine pair_risk ends G.law coordinates (G.allFees c) (fun q v => full_dep q v) coords_disjoint
    (by unfold pairCap; positivity) (by unfold rawCap; positivity)
    (full_nn hd c.nn) ?_ ?_
  · intro v
    exact (full_site s.turn.paths G.rates G.Z G.weight G.T c.F _ v).trans_le (G.site_cost hg hr c v)
  unfold allFees
  rw [← G.scales.degree]
  exact full_total s.turn.paths G.frame G.rates G.weight G.at_least
    (by unfold turnCap; positivity) c.nn c.total b

omit ha hg hr in
include htau in
theorem failure_risk (b : Arc V) :
    through ends (fun q => (Law.independent G.law).mean (G.failureCost q)) b ≤
      G.frequency b/10^7 := by
  refine le_trans ?_ (miss_rate htau (G.freq_nn b) G.normalized)
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (broken_total s.turn.paths G.frame G.rates b) (div_nonneg G.normalized.le (by norm_num)))
  unfold failureCost
  rw [← G.scales.degree]
  simp only [through,div_eq_mul_inv,Law.scale_right,Finset.sum_mul]
  exact le_rfl

end Network
end Selection

end LinearCycles.Pieces
end
