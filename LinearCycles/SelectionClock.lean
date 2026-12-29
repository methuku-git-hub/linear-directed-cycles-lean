module

public import LinearCycles.EndProtection
public import LinearCycles.SiteScale

/-! The rate of decay and the first time the phase falls below the terminal threshold. -/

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

def slack (N : ℕ) := (N:ℝ)^(-(1:ℝ)/50000)
def pace (N : ℕ) (p : ℝ) := p*(1-slack N)
def phase (N : ℕ) (p : ℝ) (k : ℕ) := (1-pace N p)^k
def goal (N : ℕ) := (N:ℝ)^(-(10:ℝ))

structure Clock (N : ℕ) (p : ℝ) : Prop where
  large : 2 ≤ (N:ℝ)
  positive : 0 < p
  half : p ≤ 1/2
  slack : Lists.slack N ≤ 1/2

namespace Clock
variable (h : Clock N p)
include h

theorem pos : 0 < (N:ℝ) := lt_of_lt_of_le (by norm_num) h.large

theorem bounds : p/2 ≤ pace N p ∧ pace N p ≤ p := by
  unfold pace
  have hp := h.positive
  have hz : 0 ≤ Lists.slack N := by unfold Lists.slack; positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h.slack hp.le]
  linarith only [mul_nonneg hp.le hz]

theorem decay : 1/2 ≤ 1-pace N p ∧ 1-pace N p < 1 := by
  constructor <;> linarith only [h.positive,h.half,h.bounds.1,h.bounds.2]

theorem limit : ∃ k, phase N p k ≤ goal N := by
  have hp := h.pos
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by linarith only [h.decay.1] : 0 ≤ 1-pace N p) h.decay.2
  exact (ht.eventually (ge_mem_nhds (by unfold goal; positivity : 0 < goal N))).exists

theorem threshold : 0 < goal N ∧ goal N ≤ 1 := by
  have hp := h.pos
  refine ⟨by unfold goal; positivity,?_⟩
  simpa only [goal,rpow_zero] using rpow_le_rpow_of_exponent_le (by linarith only [h.large] : (1:ℝ) ≤ N)
    (by norm_num : -(10:ℝ) ≤ 0)

theorem first_exit : ∃ n, phase N p n ≤ goal N ∧ (∀ k < n, goal N < phase N p k) ∧
    ∀ k ≤ n, goal N / 2 ≤ phase N p k := by
  have hh := h.limit
  let n := Nat.find hh
  have he : ∀ k < n, goal N < phase N p k := fun k hk => lt_of_not_ge (Nat.find_min hh hk)
  refine ⟨n,Nat.find_spec hh,he,fun k hk => ?_⟩
  cases k with
  | zero =>
    simp only [phase,pow_zero]
    linarith only [h.threshold.2]
  | succ k =>
    have hp := he k hk
    change _ ≤ (1-pace N p)^(k+1)
    rw [pow_succ,div_eq_mul_one_div]
    exact mul_le_mul hp.le h.decay.1 (by norm_num) (h.threshold.1.trans hp).le

theorem duration (hφ : goal N/2 ≤ phase N p k) : (k:ℝ)*p ≤ 22*log N := by
  have hp := h.pos
  have hx : exp (-(11:ℝ)*log N) ≤ goal N/2 := by
    rw [mul_comm,← rpow_def_of_pos hp]
    rw [show -(11:ℝ) = -10 - 1 by norm_num,rpow_sub hp,rpow_one]
    exact div_le_div_of_nonneg_left h.threshold.1.le (by norm_num) h.large
  have hu : phase N p k ≤ exp ((k:ℝ)*(-pace N p)) := by
    rw [exp_nat_mul]
    refine pow_le_pow_left₀ (by linarith only [h.decay.1] : 0 ≤ 1-pace N p) ?_ k
    linarith only [add_one_le_exp (-pace N p)]
  have hh := exp_le_exp.mp ((hx.trans hφ).trans hu)
  linarith only [hh,mul_le_mul_of_nonneg_left h.bounds.1 (by positivity : 0 ≤ (k:ℝ))]

end Clock
end Lists

end LinearCycles.ListChoice
end
