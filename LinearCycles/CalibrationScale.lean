module

public import LinearCycles.CalibrationEnds

/-! A single lower threshold works for all vertex sets and all distance functions. The parameters are fixed before this threshold is taken. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Geometry Model Restriction Sampling Tests Guards ListChoice
open ListChoice.Lists ListChoice.Scheme ListChoice.Limits ListChoice.RoundData

namespace Selection
variable {α ω t : ℝ} {u C : ℕ}
open Network.PairedTour
namespace Calibration
variable (P : Calibration α ω t u C) {N : ℕ} {S : Scheme V}
omit [Fintype V]

structure Fits (P : Calibration α ω t u C) (N : ℕ) (S : Scheme V) : Prop where
  base : S.base = P.J
  high : S.height = topIndex N
  width : S.width = P.w
  ordered : S.Ordered
  controlled : S.Controlled N (trialRate N P.B₁) P.c P.M
  loss : S.LossScale N P.K P.B₁ P.d
  area : EndArea P.A N
  endScale : EndScale N P.d
  signal : SignalScale N P.d
  budget : BudgetScale N
  square : squareFactor P.A ≤ (N:ℝ)
  enough : 1000 ≤ tiltCap N
  ceiling : exp (100*S.horizon) ≤ (N:ℝ)^(25*P.K)
  deep : 1 ≤ (deepWidth N:ℝ)
  pins : 2*P.A*deepWidth N ≤ tiltCap N
  ends : 2*P.A*((deepWidth N:ℝ) + S.horizon + 4*S.height) ≤ endCount N
  localRadius : 4*(S.height:ℝ) ≤ ω*N
  far : Pieces.FarBound (u^60) P.D₂ N

theorem scale : ∀ᶠ N : ℕ in atTop, ∀ (V : Type) (g : Gauge V),
    ∃ S : Scheme V, S.metric = g ∧ P.Fits N S := by
  filter_upwards [P.tall,P.uniform,P.deep,end_area P.large,end_scale P.d,signal_scale P.d,
    budget_scale,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (squareFactor P.A)),
    tiltCap_large,far_bound (u^60) P.D₂] with N ht hu hd ha he hs hb hq ht' hf
  intro V g
  obtain ⟨S,hg,hJ,hh,hw,ho⟩ := ordered_exists g P.base.large P.wide_nat ht.2
    (fun h h' => (P.base.split h h').2)
  have hm := P.powers_bound he.charge.pos ht.1 hh hw
  have h₁ := P.steps
  have h₂ := P.room
  have h₃ := hu V S hJ (P.horizons ht.1 hh hw).1 _ (he.rate_pos P.B₁)
    (he.rate_small (by omega))
  refine ⟨S,hg,hJ,hh,hw,ho,h₃,⟨he.charge,hm.1,P.high,by omega,by omega⟩,
    ha,he,hs,hb,hq,ht',hm.2,hd.1,hd.2.1,?_,?_,hf⟩
  · rw [horizon,hw,hh]
    exact hd.2.2.1
  rw [hh]
  exact hd.2.2.2

end Calibration

end Selection

end LinearCycles.Pieces
end
