module

public import LinearCycles.AfterDraws

/-! The joint estimate for strong roots applies to every admissible list and every small set simultaneously. The rate is independent of the density of the sampled arcs. -/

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

def moment (v : V) (U : Finset I) (z : I → V) (S : Finset V) :=
  ∑ k : s.Keys v d, ∑ o, m.weights (s.coreOf v d k) o *
    expTest v ω (2*momentSlope ω t) U z (s.coreOf v d k) o *
    survives m.data.frozen k * (s.coreOf v d k).smallFactor S o

include he in
theorem joint (v : V) (hv : LinearVisits (walkMetric ht e s.p s.w) U z M)
    (hu : U.card ≤ s.size^2) {S : Finset V} (hS : S.card ≤ s.size^F₀) :
    m.moment v U z S ≤ 4*(s.size:ℝ)^110 := by
  obtain ⟨A,hA,hb⟩ := local_bonus hs.ready ht' hv hu v
  have hp := G.initial_pass (expTest_nn v ω t A Prod.snd)
    hs.ready ht' (local_visits hA) (fun _ _ => le_rfl) hg hs.reserve hs.stamps m.first
    he m.order m.data.first.support m.data.sparse_first ((m.before v).2.1 A hA)
  have hl := G.fixed_transfer (ι := ↥m.data.table) m.data.frozen (G.saved _ _) v d
  have hq := G.later_pass (expTest_nn v ω t A Prod.snd)
    hs.ready ht' (local_visits hA) (fun _ _ => le_rfl) hg hs.reserve hs.stamps m.first he m.second ((m.before v).2.1 A hA) hl
    (by unfold degreeScale; positivity) le_rfl hp le_rfl m.data.first.support m.data.positive
    (fixed_partners _ G.offer_ratio _ _ _ _) ((m.later v).2.1 A hA)
  have hn := G.double_moment (expTest_nn v ω t A Prod.snd) hs.ready ht' (local_visits hA)
    (fun _ _ => le_rfl) hg m.first m.second m.data.frozen (G.saved _ _) hp hq hS
  refine le_trans (sum_le_sum fun k _ => sum_le_sum fun o _ => ?_) hn
  let b := s.coreOf v d k
  change m.weights b o * (b.hit v o * b.bonus ω (2*momentSlope ω t) U z o) *
    survives m.data.frozen k * b.smallFactor S o ≤
    m.weights b o * (b.hit v o * b.bonus ω t A Prod.snd o) *
      (2 * survives m.data.frozen k) * b.smallFactor S o
  have hh := m.nonnegative b o
  rcases hh.eq_or_lt with hz|hz
  · simp [← hz]
  by_cases hc : b.hit v o = 0
  · simp [hc]
  have hs' : 0 ≤ survives m.data.frozen k := by unfold survives; split <;> norm_num
  have he := mul_le_mul_of_nonneg_left (hb b (m.seen hz hc) o (m.carries hz)) (b.hit_unit v o).1
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hh) hs').trans_eq (by ring)

end CheckedDraws

end Network
end Selection

end LinearCycles.Pieces
end
