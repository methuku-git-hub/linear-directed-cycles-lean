module

public import LinearCycles.EndSensitivity

/-! Explicit logarithmic coefficient and power margins for protecting the waiting ends. -/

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
variable {d B K : ℕ}

def steepness (N d : ℕ) := 10000*((d:ℝ)+1)*log N
def surcharge (N : ℕ) := (N:ℝ)^(-(8:ℝ)/10000)
def trialRate (N B : ℕ) := 1 / (N:ℝ)^B
def priceScale (N K : ℕ) := (N:ℝ)^(5*K)

structure EndScale (N d : ℕ) : Prop where
  charge : ChargeScale N
  time : TimeScale N
  point : 2*steepness N d*allowance N ≤ surcharge N
  mean : 4*steepness N d*(pinCap N*endCount N) ≤ surcharge N
  log : 6*steepness N d ≤ (N:ℝ)

theorem end_scale (d : ℕ) : ∀ᶠ N in atTop, EndScale N d := by
  filter_upwards [charge_scale,time_scale,
    log_compare (20000*((d:ℝ)+1)) (by positivity) (by norm_num : -(3:ℝ)/1000 < -8/10000),
    log_compare (40000*((d:ℝ)+1)) (by positivity)
      (by norm_num : -(1:ℝ)/1000 + 1/10000 < -8/10000),
    log_compare (60000*((d:ℝ)+1)) (by positivity) (by norm_num : (0:ℝ) < 1)]
    with N hn ht hp hm hh
  rw [rpow_add hn.pos] at hm
  rw [rpow_zero,rpow_one] at hh
  refine ⟨hn,ht,?_,?_,?_⟩
  · unfold allowance steepness surcharge
    linarith only [hp]
  · unfold pinCap endCount steepness surcharge
    linarith only [hm]
  unfold steepness
  linarith only [hh]

namespace EndScale
variable (hs : EndScale N d)
include hs

theorem one : 1 ≤ (N:ℝ) := by linarith only [hs.charge.four]
theorem nn : 0 ≤ steepness N d := by
  have := log_nonneg hs.one
  unfold steepness
  positivity

theorem rate_pos (B : ℕ) : 0 < trialRate N B := by
  have := hs.charge.pos
  unfold trialRate
  positivity

theorem rate_small (hb : 20 ≤ B) : trialRate N B ≤ heavyCut N :=
  one_div_le_one_div_of_le (by have := hs.charge.pos; positivity) (pow_le_pow_right₀ hs.one hb)

theorem clock (hb : 20 ≤ B) : Clock N (trialRate N B) :=
  hs.time.clock (hs.rate_pos B) (hs.rate_small hb)

theorem surcharge_le : surcharge N ≤ 1 := by
  simpa only [surcharge,rpow_zero] using
    rpow_le_rpow_of_exponent_le hs.one (by norm_num : -(8:ℝ)/10000 ≤ 0)

theorem slope_small : steepness N d * allowance N ≤ 1/2 := by
  linarith only [hs.point,hs.surcharge_le]

theorem mean_margin (hp : 0 < p) :
    2*steepness N d*(2*p*pinCap N*endCount N) ≤ p*surcharge N := by
  linarith only [mul_le_mul_of_nonneg_left hs.mean hp.le]

theorem initial_exp :
    exp (steepness N d * (0-1/200)) = 1 / (N:ℝ)^(50*(d+1)) := by
  have hp := hs.charge.pos
  conv_rhs => rw [one_div,← exp_log (pow_pos hp (50*(d+1))),← exp_neg,log_pow]
  unfold steepness
  push_cast
  ring_nf

end EndScale
end Lists

end LinearCycles.ListChoice
end
