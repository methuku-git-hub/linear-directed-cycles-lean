module

public import LinearCycles.SelectionClock

/-! The cumulative small charges are below one half of a percent, even allowing the overshoot in the final round. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
open Filter Sampling
variable {N : ℕ} {p : ℝ}

theorem log_compare {a b : ℝ} (c : ℝ) (hc : 0 < c) (ha : a < b) :
    ∀ᶠ N : ℕ in atTop, c * log N * (N:ℝ)^a ≤ (N:ℝ)^b := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 1),
      Sites.polylog_small (sub_pos.mpr ha) c hc] with N hn hl hu
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  change 1 ≤ log (N:ℝ) at hl
  have hh : log (N:ℝ) ≤ Pieces.deepWidth N :=
    (le_self_pow₀ hl (by decide : (10:ℕ) ≠ 0)).trans (Nat.le_ceil _)
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hh hc.le).trans hu) (by positivity : 0 ≤ (N:ℝ)^a)).trans_eq ?_
  rw [← rpow_add hp,sub_add_cancel]

structure TimeScale (N : ℕ) : Prop where
  large : 2 ≤ (N:ℝ)
  slow : slack N ≤ 1/2
  duration : allowance N + 22 * log N * fineRate N ≤ 1/200

theorem time_scale : ∀ᶠ N in atTop, TimeScale N := by
  filter_upwards [eventually_ge_atTop 2,scale_compare 2 (by norm_num : -(1:ℝ)/50000 < 0),
    scale_compare 400 (by norm_num : -(3:ℝ)/1000 < 0),
    log_compare 8800 (by norm_num) (by norm_num : -(5:ℝ)/10000 < 0)] with N hn hs ha hl
  rw [rpow_zero] at hs ha hl
  refine ⟨by exact_mod_cast hn,by unfold slack; linarith only [hs],?_⟩
  unfold allowance fineRate
  linarith only [ha,hl]

theorem TimeScale.clock (h : TimeScale N) (hp : 0 < p) (hu : p ≤ heavyCut N) : Clock N p := by
  have hn : (1:ℝ) ≤ N := by linarith only [h.large]
  have ht : (2:ℝ) ≤ (N:ℝ)^20 := h.large.trans (le_self_pow₀ hn (by norm_num))
  refine ⟨h.large,hp,hu.trans ?_,h.slow⟩
  exact one_div_le_one_div_of_le (by norm_num) ht

theorem TimeScale.allowed (h : TimeScale N) (hp : 0 < p) (hu : p ≤ heavyCut N)
    (hk : goal N/2 ≤ phase N p k) : allowance N + k * (p*fineRate N) ≤ 1/200 := by
  rw [← mul_assoc]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right ((h.clock hp hu).duration hk)
    (by unfold fineRate; positivity))).trans h.duration

theorem Clock.integral (h : Clock N p) (k : ℕ) :
    ∑ j ∈ range k, p * phase N p j ≤ 2 * (1 - phase N p k) := by
  induction k with
  | zero => simp [phase]
  | succ k ih =>
    have hn : 0 ≤ phase N p k := pow_nonneg (by linarith only [h.decay.1]) _
    rw [sum_range_succ,show phase N p (k+1) = phase N p k * (1-pace N p) from pow_succ _ _]
    linarith only [ih,mul_le_mul_of_nonneg_left h.bounds.1 hn]

end Lists

end LinearCycles.ListChoice
end
