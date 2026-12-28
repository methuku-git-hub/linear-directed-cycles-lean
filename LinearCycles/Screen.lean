module

public import LinearCycles.Feedback
public import LinearCycles.MetricRegularity

/-! The continuous piecewise-linear cutoff in the information score.
Truncating before taking the logarithm gives value one at a zero mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Restriction
open DirectedCycles Finset Real
open scoped Classical

variable {a b p : ℝ}

def screen (a b p : ℝ) := clip ((-log (max p (exp (-b))) - a) / (b-a))

theorem screen_mem (a b p : ℝ) : 0 ≤ screen a b p ∧ screen a b p ≤ 1 := clip_mem _

theorem clip_zero (h : p ≤ 0) : clip p = 0 := by
  rw [clip,max_eq_left h,min_eq_right zero_le_one]

theorem clip_one (h : 1 ≤ p) : clip p = 1 := by
  rw [clip,min_eq_left (h.trans (le_max_right _ _))]

theorem screen_one (h : a < b) (hp : p ≤ exp (-b)) : screen a b p = 1 := by
  rw [screen,max_eq_right hp,log_exp,neg_neg,div_self (sub_pos.mpr h).ne']
  exact clip_one le_rfl

theorem screen_zero (h : a < b) (hp : exp (-a) ≤ p) : screen a b p = 0 := by
  have hl := log_le_log (exp_pos _) (hp.trans (le_max_left p (exp (-b))))
  rw [log_exp] at hl
  exact clip_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr h.le))

theorem screen_positive (h : a < b) (hp : screen a b p ≠ 0) : p < exp (-a) :=
  lt_of_not_ge fun he => hp (screen_zero h he)

theorem screen_loss (h : a < b) (hp : screen a b p ≠ 1) : exp (-b) < p :=
  lt_of_not_ge fun he => hp (screen_one h he)

theorem screen_score (h : a < b) (hp : 0 < p) :
    screen a b p = clip ((-log p - a) / (b-a)) := by
  rcases le_total p (exp (-b)) with he|he
  · rw [screen_one h he,clip_one]
    have ht := log_le_log hp he
    rw [log_exp] at ht
    exact (one_le_div (sub_pos.mpr h)).mpr (by linarith)
  rw [screen,max_eq_left he]

theorem clip_continuous : Continuous clip := continuous_const.min (continuous_const.max continuous_id)

theorem screen_continuous (a b : ℝ) : Continuous (screen a b) := by
  have h : Continuous (fun p : ℝ => log (max p (exp (-b)))) :=
    (continuous_id.max continuous_const).log fun p => (lt_of_lt_of_le (exp_pos _) (le_max_right p _)).ne'
  exact clip_continuous.comp ((h.neg.sub continuous_const).div_const (b-a))

end LinearCycles.Restriction
end
