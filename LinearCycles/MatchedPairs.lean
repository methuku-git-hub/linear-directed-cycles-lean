module

public import LinearCycles.StationTests
public import LinearCycles.StationError

/-! Choose the sampling density after prescribing the leading coefficient. The single set of matchings works at all distances, including for a repeated vertex. -/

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

def densityCost (u C : ℕ) (α : ℝ) :=
  (400*10^10)*(8*10^10*512)*spreadConstant u (u^60) C α

theorem density_choice {c₀ : ℝ} (ha : 0 < α) (hc : 0 < c₀) (u C : ℕ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 ∧ densityCost u C α * γ₀ ≤ c₀ := by
  have hh : 0 < densityCost u C α := by
    unfold densityCost
    have := spreadConstant_pos u (u^60) (C := C) ha
    positivity
  exact ⟨min 1 (c₀ / densityCost u C α),lt_min zero_lt_one (div_pos hc hh),
    min_le_left _ _,(le_div_iff₀' hh).mp (min_le_right _ _)⟩

namespace CheckedDraws
variable {G hs hg ht'} (m : G.CheckedDraws hs hg ht' d J₀)
    {c₀ : ℝ}

def PairLimited (j : V → Fin (options s.size)) (c₀ : ℝ) :=
  ∀ v w r, 0 ≤ r → best (walkMetric ht e s.p s.w) v w ≤ exp (-r) →
    m.eligibleSum v w j ≤ c₀*exp (-(spreadRate α C*r)) + Sites.cutoff s.size J₀

include he in
theorem pair_choice (hc : 0 < c₀) (hd : densityCost u C α * γ₀ ≤ c₀) :
    ∃ j, m.PairLimited j c₀ := by
  obtain ⟨j,hj⟩ := m.choose_indices he
  refine ⟨j,fun v w r hr hdist => ?_⟩
  by_cases hw : w ∈ s.nearSites v
  · have hp := le_of_not_ge (hj v w hw)
    have hm := m.average_pair he v w hr hdist
    have ha : 400*10^10*pairCoefficient u C α γ₀ r ≤ c₀*exp (-(spreadRate α C*r)) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
      unfold densityCost pairCoefficient Selection.factor
      ring
    linarith only [hp,hm,ha,pair_slack G.scales.large he.initial]
  rw [m.outside_zero v w j hw]
  unfold Sites.cutoff
  positivity

end CheckedDraws

end Network
end Selection

end LinearCycles.Pieces
end
