module

public import LinearCycles.GuardSuccess

/-! A common size threshold for the loss estimate and the small-set exponential, depending only on the number of slots per piece. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Pieces Sites Filter
variable {r F₀ D₂ : ℕ} {c₀ : ℝ} {p : Plan}
variable {T : Type} [Fintype T] {E : Experiment P V ρ δ N} {J : ℕ → ι} {x : ∀ i, Ω i}
variable {F : Sites.Family T (Place p) V} {Y₀ : T → Finset (Place p)} {o : T}
variable {B₀ : Finset (Place p × V)}
variable {W : ∀ o, Prices (guardSlots F Y₀ o) (spacing N) c₀}
variable {u : T → ℝ}

def bonus (N : ℕ) := ((N:ℝ)^((1:ℝ)/5000))⁻¹

structure LastScale (r N : ℕ) : Prop extends WindowScale r N where
  high : 10000 ≤ N
  feeSmall : 260000*(windowSize r N:ℝ) ≤ (N:ℝ)^((1:ℝ)/20)
  bonusSmall : 4*(windowSize r N:ℝ) ≤ (N:ℝ)^((1:ℝ)/5000)

theorem last_scale (r : ℕ) : ∀ᶠ N in atTop, LastScale r N := by
  filter_upwards [window_scale r,eventually_ge_atTop 10000,
    polylog_small (by norm_num : (0:ℝ) < 1/20) (1560000*((r+3:ℕ):ℝ)) (by positivity),
    polylog_small (by norm_num : (0:ℝ) < 1/5000) (24*((r+3:ℕ):ℝ)) (by positivity)]
    with N h hn he hh
  refine ⟨h,hn,le_trans (le_of_eq ?_) he,le_trans (le_of_eq ?_) hh⟩ <;>
    unfold windowSize <;> push_cast <;> ring

namespace LastScale
variable (h : LastScale r N)
include h

theorem negligible (hk : 1 ≤ K) : cutoff N K ≤ 1/10000 := by
  have hh : (10000:ℝ) ≤ N := by exact_mod_cast h.high
  rw [cutoff,one_div]
  exact inv_anti₀ (by norm_num) (hh.trans (le_self_pow₀ (by linarith) (by omega)))

theorem end_bound (hd : 400 ≤ D₂) (hr : ρ ≤ siteLimit N) :
    Stage.endError r N D₂ ρ ≤ 2/10000 := by
  have hp := h.pos
  have hh : 26*((windowSize r N:ℝ)*siteLimit N) ≤ 1/10000 := by
    rw [siteLimit,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [h.feeSmall]
  have he := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (windowSize r N:ℝ))
  rw [Stage.endError]
  linarith only [he,hh,h.negligible (by omega : 1 ≤ D₂/10)]

theorem bonus_bound : bonus N * (windowSize r N:ℝ) ≤ 1/4 := by
  have hp := h.pos
  rw [bonus,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  linarith only [h.bonusSmall]

end LastScale

end LinearCycles.Guards
end
