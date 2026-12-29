module

public import LinearCycles.OscTail

/-! For a sum of independent nonnegative terms the upper deviation from twice the mean has a tail depending only on the largest term and the additive threshold. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

variable (f : ∀ i, Ω i → ℝ) {b H t : ℝ}

def totalLoad (x : ∀ i, Ω i) := ∑ i, f i (x i)
def averageLoad := ∑ i, (P i).mean (f i)

theorem mean_load : (independent P).mean (totalLoad f) = averageLoad P f := by
  unfold totalLoad averageLoad
  rw [Law.sum]
  exact sum_congr rfl fun i _ => coordinate_mean P i (f i)

omit [∀ i, Fintype (Ω i)] in
theorem load_oscillation (hn : ∀ i a, 0 ≤ f i a) : Oscillates (totalLoad f) f := by
  intro j x a a'
  unfold totalLoad
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single j]
  · rw [Function.update_self,Function.update_self]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hn _ _),abs_of_nonneg (hn _ _)])
  · intro i _ hi
    rw [Function.update_of_ne hi,Function.update_of_ne hi,sub_self]
  simp

theorem load_tail (hn : ∀ i a, 0 ≤ f i a) (hb : ∀ i a, f i a ≤ b) (hb' : 0 < b)
    (ht : 0 < t) (hh : 0 ≤ H) (h : 12*b*H ≤ t) :
    (independent P).prob (fun y => 2*averageLoad P f + t ≤ totalLoad f y) ≤ exp (-H) := by
  let μ := averageLoad P f
  have hμ : 0 ≤ μ := sum_nonneg fun i _ => ge_zero _ (hn i)
  have hu := osc_tail P (load_oscillation f hn) hb hb'
    (le_rfl : 2*b*μ ≤ 2*b*μ) (by positivity) (by positivity : 0 < μ + t)
  rw [mean_load,show averageLoad P f + (μ+t) = 2*averageLoad P f + t by unfold μ; ring] at hu
  refine hu.trans (exp_le_exp.mpr (neg_le_neg ((le_div_iff₀ (by positivity)).mpr ?_)))
  have h₁ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ μ+t)
  linarith only [h₁,mul_nonneg hh (mul_nonneg hb'.le ht.le),mul_nonneg hμ (add_nonneg hμ ht.le)]

end LinearCycles.Law
end
