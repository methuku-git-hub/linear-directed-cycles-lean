module

public import LinearCycles.TourWeights
public import LinearCycles.TourCharges

/-! Restricting sums through strong roots to realized turns. The turn index and the local family index are both kept, so equal lists in different families are counted separately. -/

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
open Cascade

def strongSum (v : V) (f : ∀ b : s.Core, b.words → ℝ) :=
  ∑ i, ∑ l : s.Row v d (p.record i), ∑ o, p.mass i l.val o * f (p.family i l.val) o

theorem strong_pairs {w : V} {r : ℝ} (hr : 0 ≤ r)
    (hdist : best (walkMetric ht e s.p s.w) v w ≤ exp (-r)) :
    p.strongSum v (pairTest v w) ≤ c₀*exp (-(spreadRate α C*r)) + cutoff s.size J₀ := by
  refine le_trans ?_ ((p.sum_restrict (p.draws.forTurn v w) (p.draws.turn_nn v w)).trans
    (p.pairs v w r hr hdist))
  refine sum_le_sum fun i _ => ?_
  rw [CheckedDraws.forTurn,p.saved]
  refine sum_le_sum fun l _ => sum_le_sum fun o _ => ?_
  exact mul_le_mul_of_nonneg_right (p.mass_bounds _ _ _).2 (pairTest_nn _ _ _ _)

def raw (v : V) (f : ∀ b : s.Core, b.words → ℝ) (k : s.Keys v d) :=
  ∑ o, p.draws.weights (s.coreOf v d k) o * f (s.coreOf v d k) o * survives p.draws.data.frozen k

theorem strong_le (v : V) {f : ∀ b : s.Core, b.words → ℝ} (hf : ∀ b o, 0 ≤ f b o) :
    p.strongSum v f ≤ ∑ k, p.raw v f k := by
  have hn (k : s.Keys v d) : 0 ≤ p.raw v f k := by
    have hs : 0 ≤ survives p.draws.data.frozen k := by unfold survives; split <;> norm_num
    exact sum_nonneg fun o _ => mul_nonneg (mul_nonneg (p.draws.nonnegative _ _) (hf _ _)) hs
  rw [Fintype.sum_prod_type]
  let g (q : Turn V) := ∑ j : Sigma (s.Row v d), p.raw v f (q,j)
  have hh : ∑ i, g (p.turn i) ≤ ∑ q, g q := by
    rw [← sum_image p.injective.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => hn _)
  refine le_trans (sum_le_sum fun i _ => ?_) hh
  rw [show g (p.turn i) = _ from Fintype.sum_sigma (fun j => p.raw v f (p.turn i,j))]
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => hn _) (mem_univ (p.record i)))
  refine sum_le_sum fun l _ => sum_le_sum fun o _ => ?_
  simp only [survives,p.saved,ite_true,mul_one]
  exact mul_le_mul_of_nonneg_right (p.mass_bounds _ _ _).2 (hf _ _)

include he in
theorem strong_moment (v : V) (hz : LinearVisits (walkMetric ht e s.p s.w) U z M)
    (hu : U.card ≤ s.size^2) (hS : S.card ≤ s.size^F₀) :
    p.strongSum v (fun b o => expTest v ω (2*momentSlope ω t) U z b o * b.smallFactor S o) ≤
      4*(s.size:ℝ)^110 := by
  refine le_trans (p.strong_le v (fun _ _ => mul_nonneg (expTest_nn _ _ _ _ _ _ _) (exp_pos _).le))
    (le_trans ?_ (p.draws.joint he v hz hu hS))
  exact sum_le_sum fun k _ => sum_le_sum fun o _ => by
    rw [← mul_assoc,mul_right_comm _ ((s.coreOf v d k).smallFactor S o)]

end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
