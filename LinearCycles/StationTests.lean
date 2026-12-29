module

public import LinearCycles.StationAverage
public import LinearCycles.StationLocal

/-! A single choice of matchings keeps every eligible pair weight below twice its mean plus the additive tolerance. Each vertex has one bad event, grouped over the nearby second sites. -/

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
open Sites Cascade
variable {q : Turn V} {w : V}
variable (v w : V) (j : V → Fin (options s.size))

def highPair := 2*m.expectation v w + cutoff s.size (2*J₀) ≤ m.eligibleSum v w j

theorem high_reads :
    ReadsOn m.data.choiceLaw (region X (s.size^4) id {v}) (m.highPair v w) :=
  fun x y hx hy he => by unfold highPair; rw [m.near_read v w x y hx hy he]

include he

theorem high_tail :
    (independent m.data.choiceLaw).prob (m.highPair v w) ≤ exp (-((s.size:ℝ)^20)) := by
  have hp : 0 < (s.size:ℝ) := zero_lt_one.trans_le G.scales.one
  have hh := load_tail m.data.choiceLaw (m.stationSum v w)
    (m.station_nonneg v w) (m.station_upper he v w)
    (by unfold stationPrice cutoff; positivity) (by unfold cutoff; positivity) (by positivity)
    (station_margin he G.scales.large)
  rw [funext (m.station_total v w)] at hh
  exact hh

theorem choose_indices : ∃ j : V → Fin (options s.size),
    ∀ v, ∀ w ∈ s.nearSites v, ¬ m.highPair v w j := by
  let F := groupAt s.nearSites m.highPair
  have hl : 1 ≤ height s.size := one_le_pow₀ G.scales.one
  have hf : F.Bounds m.data.choiceLaw X (s.size^4) id (6*height s.size) (8*height s.size) := by
    refine group_bounds _ _ _ (by linarith) G.volume_estimate
      (fun v w _ => m.high_reads v w) (fun v w _ => m.high_tail he v w) G.test_volume ?_
    have h₁ : (s.size:ℝ)^10 ≤ height s.size := pow_le_pow_right₀ G.scales.one (by decide)
    have h₂ : 192*height s.size ≤ (s.size:ℝ)^20 := power_pay G.scales.large (by decide)
    linarith only [hl,h₁,h₂]
  have hm : (200:ℝ) ≤ height s.size :=
    (show (200:ℝ) ≤ s.size by exact_mod_cast G.scales.large).trans
      (le_self_pow₀ G.scales.one (by decide : 15 ≠ 0))
  obtain ⟨j,_,hj⟩ := Family.choose _ _ hf (by linarith) (by linarith)
  exact ⟨j,fun v w hw ht => hj v ⟨w,hw,ht⟩⟩

end CheckedDraws

end Network
end Selection

end LinearCycles.Pieces
end
