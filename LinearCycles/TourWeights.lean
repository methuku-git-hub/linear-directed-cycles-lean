module

public import LinearCycles.TourDelete
public import LinearCycles.TourMargins

/-! The trimmed weights have the required total and retain the individual comparisons, including the joint exponential bound for arbitrarily chosen small sets. -/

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
namespace PairedTour
variable {G hs hg ht'} {c₀ : ℝ} (p : G.PairedTour hs hg ht' d J₀ c₀)
open Sites Allocation
variable {i j : p.slots} {v : V}
variable {I : Type} {U : Finset I} {z : I → V} {S : Finset V}

abbrev mass (i : p.slots) (l : s.Index (p.record i)) := p.adjusted (p.family i l) i

theorem mass_bounds (i : p.slots) (l : s.Index (p.record i)) (o : (p.family i l).words) :
    0 ≤ p.mass i l o ∧ p.mass i l o ≤ p.draws.weights (p.family i l) o :=
  p.adjusted_bounds _ _ _

include he

theorem mass_total (hm : TourMargins s.size) (i : p.slots) (l : s.Index (p.record i)) :
    999/1000 ≤ ∑ o, p.mass i l o ∧ ∑ o, p.mass i l o ≤ 1001/1000 := by
  have hi := p.draws.individual he (p.original i) l
  refine ⟨?_,(sum_le_sum fun o _ => (p.mass_bounds i l o).2).trans hi.upper⟩
  have hh : 9993/10000 ≤ ∑ o, p.draws.weights (p.family i l) o := hi.lower
  unfold mass
  linarith only [hh,p.deletion_bound he i l,hm.loss]

theorem mass_site (i : p.slots) (l : s.Index (p.record i)) (v : V) :
    (∑ o, if Guards.visits (p.family i l).sites v o then p.mass i l o else 0) ≤
      2 * max ((p.family i l).sites.site v) (cutoff s.size D₂) := by
  refine le_trans (sum_le_sum fun o _ => ?_) ((p.draws.individual he (p.original i) l).site v)
  split
  · exact (p.mass_bounds _ _ _).2
  exact le_rfl

theorem mass_avoid (l : s.Index (p.record i)) {o : (p.family i l).words}
    (ho : 0 < p.mass i l o) (hv : Guards.visits (p.family i l).sites v o)
    (hb : (p.family i l).sites.bulk s.size D₂ v) (j : p.slots) : v ∉ p.fixed j := by
  obtain ⟨a,ha,rfl⟩ := hv
  exact fun h => (p.draws.individual he (p.original i) l).avoid o
    (ho.trans_le (p.mass_bounds _ _ _).2) a ha hb (p.fixed_subset j h)

theorem mass_moment (i : p.slots) (l : s.Index (p.record i))
    (hz : LinearVisits (walkMetric ht e s.p s.w) U z M)
    (hu : U.card ≤ s.size^2) (hS : S.card ≤ s.size^F₀) :
    (∑ o, p.mass i l o * (p.family i l).bonus ω (2*momentSlope ω t) U z o *
      (p.family i l).smallFactor S o) ≤ 4*(s.size:ℝ)^110 := by
  refine le_trans (sum_le_sum fun o _ => ?_)
    ((p.draws.individual he (p.original i) l).moment hz hu S hS)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p.mass_bounds _ _ _).2
    (exp_pos _).le) (exp_pos _).le

end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
