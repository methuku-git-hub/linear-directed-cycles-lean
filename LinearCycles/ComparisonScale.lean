module

public import LinearCycles.ScorePhase

/-! Take the comparison constant and base radius first, then a sufficiently small density. The remaining size threshold is uniform over all later choices of the horizon and activation rate. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}

open Filter
omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem horizon_goal (hN : (1:ℝ) ≤ N) (hh : 2*log N ≤ S.horizon) : S.fog ≤ goal N := by
  have hn : 0 < (N:ℝ) := by linarith
  rw [fog,goal,rpow_def_of_pos hn,exp_le_exp]
  linarith only [log_nonneg hN,hh]

def densityLimit (J : ℕ) (M : ℝ) :=
  min (1/(12*exp (2*(J:ℝ)+10))) (1/(768*M*exp (2*(J:ℝ)+10)))

theorem positive_limit (J : ℕ) (hm : 0 < M) : 0 < densityLimit J M := by
  unfold densityLimit
  positivity

theorem scales (V : Type) (J : ℕ) (hm : 0 < M) (hc : 0 < c) (hl : c ≤ densityLimit J M) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Scheme V, S.base = J → 2*log N ≤ S.horizon →
    ∀ p, 0 < p → p ≤ heavyCut N → S.Controlled N p c M := by
  filter_upwards [round_scale,elapsed_small M hm,eventually_ge_atTop 1,
    Sampling.scale_compare (2/c) (show (0:ℝ) < 2 by norm_num)] with N hr he hn hh
  intro S hj ht p hp hu
  have hc₁ := (le_div_iff₀ (by positivity)).mp (hl.trans (min_le_left _ _))
  have hc₂ := (le_div_iff₀ (by positivity)).mp (hl.trans (min_le_right _ _))
  have hw : Window N p (c*S.multiplier) S.fog := by
    refine ⟨hr,hp,hu,mul_nonneg hc.le (exp_pos _).le,?_,(exp_pos _).le,
      horizon_goal (by exact_mod_cast hn) ht⟩
    unfold multiplier
    rw [hj]
    linarith only [hc₁]
  refine ⟨hw,hc,hm,?_,ht,he p _ _ hw ?_⟩
  · rw [rpow_zero,rpow_two,mul_one] at hh
    linarith only [(div_le_iff₀ hc).mp hh]
  unfold multiplier
  rw [hj]
  linarith only [hc₂]

omit [DecidableEq I] in
theorem Controlled.tangent_decay (hg : S.Controlled N p c M) (hk : goal N/2 ≤ phase N p k)
    (hc : S.Affordable D (S.board N p c M k Z) s.item N) (hf : S.FarBound D s)
    (ha : S.valid a) (hd : (S.radius a:ℝ) < S.metric.dist a.1 z) :
    ∑ q ∈ S.visiting D a z, S.tangent D (S.board N p c M k Z) s.item a q ≤
      if S.metric.dist a.1 z ≤ S.horizon then exp (-(5*S.metric.dist a.1 z/2))
      else exp (-(70*S.horizon)) := by
  split
  next hu => exact tangent_near hc (hg.admissible hk Z) (fun _ => s.nonneg _ _) ha hd hu
  next hu =>
    exact tangent_far hc (hg.admissible hk Z) hg.1.clock.pos (hg.floor hk Z)
      hg.2.2.2.2.1 hf (lt_of_not_ge hu)

end Scheme

end LinearCycles.ListChoice
end
