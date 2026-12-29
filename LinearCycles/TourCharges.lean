module

public import LinearCycles.TourMargins

/-! At each vertex, at most one arc has a flag. Restoring its two turns to the eligible charge bound costs at most two individual caps. -/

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

def flag (v : V) (i : p.slots) :=
  v ∈ G.flagged p.costs (p.arc i) (Sampling.choices p.draws.data.x (p.arc i))

theorem one_flag (v : V) : (univ.filter (p.flag v)).card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => ?_
  by_contra h
  have ha := p.draws.data.first.accepted _ Subset.rfl
  have hd := G.reservation_disjoint p.costs ha (p.order i).val.property (p.order j).val.property
    (fun he => h (p.unique_arc (a₁ := i) (a₂ := j) he))
  exact disjoint_left.mp hd (mem_filter.mp hi).2 (mem_filter.mp hj).2

def flaggedCost (v : V) (i : p.slots) := if p.flag v i then contactCut s.size else 0

theorem flag_total (v : V) : ∑ i, p.flaggedCost v i ≤ contactCut s.size := by
  unfold flaggedCost
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (by unfold contactCut; positivity) (by exact_mod_cast p.one_flag v)

def bill (v : V) (q : Turn V) := G.siteLoad p.costs D₂ p.draws.data.x q v

theorem bill_nn (v : V) (q : Turn V) : 0 ≤ p.bill v q := by
  rw [bill,siteLoad]
  split
  · exact le_rfl
  unfold Sampling.load
  cases Sampling.record G.Z G.weight G.T q p.draws.data.x with
  | none => exact le_rfl
  | some z =>
    change 0 ≤ interior s D₂ z v
    refine sum_nonneg fun l _ => ?_
    rw [Sites.Family.charge]
    split
    · exact mul_nonneg (by unfold inflation; positivity) ((s.atIndex z l).sites.site_unit v).1
    exact le_rfl

theorem restore (v : V) (i : p.slots) :
    interior s D₂ (p.record i) v ≤ p.bill v (p.turn i) +
      (p.flaggedCost v i + p.flaggedCost v (finRotate _ i)) := by
  have hh : interior s D₂ (p.record i) v ≤ contactCut s.size :=
    (interior_le _ _).trans p.draws.data.scales.middle
  have hn (i : p.slots) : 0 ≤ p.flaggedCost v i := by
    unfold flaggedCost
    split
    · unfold contactCut; positivity
    exact le_rfl
  rw [bill,siteLoad]
  split
  next h =>
    rw [zero_add]
    change p.flag v i ∨ p.flag v (finRotate _ i) at h
    rcases h with h|h
    · exact hh.trans (le_add_of_le_of_nonneg (ite_eq_left h).symm.le (hn _))
    exact hh.trans (le_add_of_nonneg_of_le (hn _) (ite_eq_left h).symm.le)
  simp only [Sampling.load,p.original,Paths.extend]
  exact le_add_of_nonneg_right (add_nonneg (hn _) (hn _))

theorem site_total (hm : TourMargins s.size) (v : V) :
    ∑ i, ∑ l : s.Index (p.record i), (p.family i l).sites.charge s.size D₂ v ≤ siteCap s.size := by
  refine le_trans (sum_le_sum fun i _ => p.restore v i) ?_
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp (finRotate p.size) (p.flaggedCost v)]
  have hc := (p.sum_restrict (p.bill v) (p.bill_nn v)).trans_lt (p.draws.data.charge_sum p.choices v)
  exact (add_le_add hc.le ((add_le_add (p.flag_total v) (p.flag_total v)).trans_eq
    (two_mul _).symm)).trans hm.site

end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
