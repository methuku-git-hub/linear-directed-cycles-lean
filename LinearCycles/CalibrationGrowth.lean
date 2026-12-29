module

public import LinearCycles.Calibration

/-! Comparison horizons and their powers. These estimates use only the common scale and constants, independently of the vertex set. -/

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

theorem wide_nat : 5 ≤ P.w := by
  have h : (5:ℝ) ≤ P.w := by linarith only [P.large,P.wide]
  exact_mod_cast h

theorem high : 200 ≤ P.K := by have := P.height; omega
theorem steps : 2100 ≤ P.B₁ := by have := P.slow; omega
theorem initial : 100*P.K ≤ P.J₀ := by have := P.depth; omega
theorem enough : P.J₀ ≤ P.D₂ := by have := P.powers.first; have := P.powers.second; omega
theorem room : 1000*(P.K+P.B₁) ≤ P.d := by have := P.depth; have := P.powers.first; omega
theorem strong : 100*P.K ≤ P.d := by have := P.room; omega

omit [Fintype V]

theorem horizons (hn : 1 ≤ log (N:ℝ)) (hh : S.height = topIndex N)
    (hw : S.width = P.w) : 2*log N ≤ S.horizon ∧
    42*log N + 4*S.horizon ≤ (P.K:ℝ)*log N := by
  have h₁ : (5:ℝ) ≤ P.w := by exact_mod_cast P.wide_nat
  have h₂ : (200:ℝ) + 4*100002*P.w ≤ P.K := by exact_mod_cast P.height
  rw [horizon,hw,hh]
  constructor
  · linarith only [top_lower N,hn,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (topIndex N))]
  linarith only [hn,mul_le_mul_of_nonneg_left (top_upper hn) (Nat.cast_nonneg P.w),
    mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ log (N:ℝ)),Nat.cast_nonneg (α := ℝ) P.w]

theorem powers_bound (hp : 0 < (N:ℝ)) (hn : 1 ≤ log (N:ℝ)) (hh : S.height = topIndex N)
    (hw : S.width = P.w) : S.inflation N ≤ (N:ℝ)^P.K ∧
      exp (100*S.horizon) ≤ (N:ℝ)^(25*P.K) := by
  have h := (P.horizons hn hh hw).2
  constructor
  · rw [Scheme.inflation,← exp_log (pow_pos hp 42),← exp_add,← exp_log (pow_pos hp P.K),
      exp_le_exp,log_pow,log_pow]
    push_cast
    exact h
  rw [← exp_log (pow_pos hp (25*P.K)),exp_le_exp,log_pow]
  push_cast
  linarith only [h,hn]

theorem tall : ∀ᶠ N : ℕ in atTop, 1 ≤ log (N:ℝ) ∧ P.J < topIndex N := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop ((P.J:ℝ)+1))] with N hn
  change (P.J:ℝ)+1 ≤ log (N:ℝ) at hn
  refine ⟨by linarith only [hn,Nat.cast_nonneg (α := ℝ) P.J],?_⟩
  have hh : (P.J:ℝ) < topIndex N := by
    linarith only [hn,top_lower N,Nat.cast_nonneg (α := ℝ) P.J]
  exact_mod_cast hh

end Calibration

end Selection

end LinearCycles.Pieces
end
