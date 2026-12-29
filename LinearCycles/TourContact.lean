module

public import LinearCycles.TourFixed

/-! A contact pays for every middle-site conflict with a separated turn. The total cost decreases on restricting to the actual tour. -/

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

abbrev family (i : p.slots) (l : s.Index (p.record i)) := s.atIndex (p.record i) l
def contact (j i : p.slots) := G.meeting p.costs p.draws.data.x (p.turn j) (p.turn i)

theorem sum_restrict (f : Turn V → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ i, f (p.turn i) ≤ ∑ q ∈ p.eligible, f q := by
  rw [← sum_image p.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun i _ => p.available i)
    (fun q _ _ => hf q)

theorem nonneg_contact (j i : p.slots) : 0 ≤ p.contact j i :=
  contact_nn (G.payment_nn p.costs p.draws.data.x) _ _

theorem total_contact (i : p.slots) : ∑ j, p.contact j i < orderCap s.size :=
  (p.sum_restrict (fun q => G.meeting p.costs p.draws.data.x q (p.turn i))
    (fun _ => contact_nn (G.payment_nn p.costs p.draws.data.x) _ _)).trans_lt
      (p.draws.data.contact_sum p.choices (p.available i))

theorem contact_eq (hji : p.apart j i) :
    p.contact j i = ∑ v, p.costs.F (p.record j) v * p.costs.F (p.record i) v := by
  simp only [contact,meeting,pairCharge,ite_eq_left (p.distinct hji),payment,Sampling.load,
    p.original,Paths.extend]

theorem charge_pos (i : p.slots) (l : s.Index (p.record i)) (v : V) :
    0 ≤ (p.family i l).sites.charge s.size D₂ v := by
  rw [Sites.Family.charge]
  split
  · exact mul_nonneg (by unfold inflation; positivity) ((p.family i l).sites.site_unit v).1
  exact le_rfl

theorem middle_price (l : s.Index (p.record i))
    (hv : v ∈ (p.family i l).sites.middle s.size D₂) :
    (p.family i l).sites.site v ≤ p.costs.F (p.record i) v := by
  refine le_trans ?_ ((single_le_sum (fun k _ => p.charge_pos i k v) (mem_univ l)).trans
    (middle_paid hs.ready hs.stamps (p.record i) v))
  rw [Sites.Family.charge,ite_eq_left hv]
  exact le_mul_of_one_le_left ((p.family i l).sites.site_unit v).1
    (one_le_rpow G.scales.one (by norm_num))

theorem paid (l : s.Index (p.record i)) (hv : v ∈ (p.family i l).sites.middle s.size D₂)
    (hf : v ∈ p.fixed j) :
    (p.family i l).sites.site v ≤ p.costs.F (p.record j) v * p.costs.F (p.record i) v :=
  (p.middle_price l hv).trans (le_mul_of_one_le_left (p.costs.nn _ _) (p.costs.covers _ _ hf))

end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
