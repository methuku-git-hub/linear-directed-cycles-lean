module

public import LinearCycles.TourContact

/-! The two small errors used after restricting to a tour. Both thresholds are independent of the density. -/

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

def siteCap (N : ℕ) := (N:ℝ)^(-(1:ℝ)/1000)

structure TourMargins (N : ℕ) : Prop where
  loss : 2*orderCap N ≤ 3/10000
  site : orderCap N + 2*contactCut N ≤ siteCap N

theorem tour_margins : ∀ᶠ N in atTop, TourMargins N := by
  filter_upwards [eventually_ge_atTop 1,
    scale_compare 10000 (by norm_num : -(3:ℝ)/1000 < 0),
    scale_compare 3 (by norm_num : -(3:ℝ)/1000 < -1/1000)] with N hn ha hb
  have hc : contactCut N ≤ orderCap N :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  rw [rpow_zero] at ha
  constructor
  · unfold orderCap
    linarith only [ha]
  · exact le_trans (by linarith only [hc] : orderCap N + 2*contactCut N ≤ 3*orderCap N) hb



end Network
end Selection

end LinearCycles.Pieces
end
