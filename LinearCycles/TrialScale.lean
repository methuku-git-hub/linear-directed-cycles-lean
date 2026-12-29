module

public import LinearCycles.TrialSurvivors

/-! Numerical margins for heavy and light charges, with the activation rate left free below a fixed power. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
open Filter Sampling

def heavyCut (N : ℕ) := 1 / (N:ℝ)^20
def allowance (N : ℕ) := (N:ℝ)^(-(3:ℝ)/1000)
def fineRate (N : ℕ) := (N:ℝ)^(-(5:ℝ)/10000)
def exponent (N : ℕ) := (N:ℝ)^12

structure ChargeScale (N : ℕ) : Prop where
  large : 4 ≤ N
  cap : pinCap N ≤ 1
  load : 12 * endCount N ≤ (N:ℝ)
  margin : endCount N * pinPeak N ≤ allowance N / 2
  mean : 3 * heavyCut N * endCount N ≤ allowance N / 4
  tail : exponent N * (24 * heavyCut N) ≤ allowance N / 2
  fine : 2 * pinCap N * endCount N ≤ fineRate N / 2
  fineTail : exponent N * (24 * ((N:ℝ)^2 * heavyCut N ^ 3)) ≤ fineRate N

theorem charge_scale : ∀ᶠ N in atTop, ChargeScale N := by
  filter_upwards [eventually_ge_atTop 4,
    scale_compare 1 (by norm_num : -(1:ℝ)/1000 < 0),
    scale_compare 12 (by norm_num : (1:ℝ)/10000 < 1),
    scale_compare 2 (by norm_num : (1:ℝ)/10000 + (-9/1000) < -3/1000),
    scale_compare 12 (by norm_num : (1:ℝ)/10000 - 20 < -3/1000),
    scale_compare 48 (by norm_num : (12:ℝ) - 20 < -3/1000),
    scale_compare 4 (by norm_num : -(1:ℝ)/1000 + 1/10000 < -5/10000),
    scale_compare 24 (by norm_num : (12:ℝ) + 2 - 20*3 < -5/10000)]
    with N hN hc hl hm he ht hf hg
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [rpow_zero,one_mul] at hc
  rw [rpow_one] at hl
  rw [rpow_add hp] at hm hf
  rw [rpow_sub hp,show (20:ℝ) = ↑(20:ℕ) by norm_num,rpow_natCast] at he
  rw [rpow_sub hp,show (20:ℝ) = ↑(20:ℕ) by norm_num,rpow_natCast,
    show (12:ℝ) = ↑(12:ℕ) by norm_num,rpow_natCast] at ht
  rw [rpow_sub hp,rpow_add hp,rpow_two,show (12:ℝ) = ↑(12:ℕ) by norm_num,rpow_natCast,
    show (20:ℝ)*3 = ↑(60:ℕ) by norm_num,rpow_natCast] at hg
  refine ⟨hN,hc,hl,?_,?_,?_,?_,?_⟩
  · unfold endCount pinPeak allowance
    linarith only [hm]
  · unfold heavyCut endCount allowance
    rw [div_eq_mul_one_div] at he
    linarith only [he]
  · unfold heavyCut exponent allowance
    rw [div_eq_mul_one_div] at ht
    linarith only [ht]
  · unfold pinCap endCount fineRate
    linarith only [hf]
  unfold exponent heavyCut fineRate
  refine le_trans ?_ hg
  apply le_of_eq
  field_simp

end Lists

end LinearCycles.ListChoice
end
