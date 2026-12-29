module

public import LinearCycles.CalibrationGrowth

/-! Bound the width of the two exceptional balls, the comparison horizon and the local radii by the allowed powers. Transfer the round estimates uniformly to any vertex set. -/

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

theorem deep : ∀ᶠ N : ℕ in atTop, 1 ≤ (deepWidth N:ℝ) ∧
    2*P.A*deepWidth N ≤ tiltCap N ∧
    2*P.A*((deepWidth N:ℝ) + P.w*(topIndex N:ℝ) + 4*topIndex N) ≤ endCount N ∧
    4*(topIndex N:ℝ) ≤ ω*N := by
  have hA : 0 < P.A := by linarith only [P.large]
  have ho := P.pos
  filter_upwards [P.tall,eventually_ge_atTop 1,
    Sites.polylog_small (by norm_num : (0:ℝ) < 1/100000) (2*P.A) (by positivity),
    Sites.polylog_small (by norm_num : (0:ℝ) < 1/10000)
      (2*P.A*(1+((P.w:ℝ)+4)*100002)) (by positivity),
    log_compare (4*100002/ω) (by positivity) (by norm_num : (0:ℝ) < 1)]
    with N hN hn h₁ h₂ h₃
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have h := hN.1
  have hl : log (N:ℝ) ≤ (deepWidth N:ℝ) :=
    (le_self_pow₀ h (by decide : (10:ℕ) ≠ 0)).trans (Nat.le_ceil _)
  have ht : (topIndex N:ℝ) ≤ 100002 * log N := by linarith only [top_upper h]
  refine ⟨h.trans hl,?_,le_trans ?_ h₂,?_⟩
  · rwa [tiltCap,div_eq_mul_one_div,← rpow_def_of_pos hp]
  · have he := ht.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left he
      (show 0 ≤ 2*P.A*((P.w:ℝ)+4) by positivity)]
  rw [rpow_zero,rpow_one,mul_one,div_mul_eq_mul_div,div_le_iff₀' ho] at h₃
  linarith only [ht,h₃]

theorem uniform : ∀ᶠ N : ℕ in atTop, ∀ (V : Type) (S : Scheme V), S.base = P.J →
    2*log N ≤ S.horizon → ∀ p, 0 < p → p ≤ heavyCut N → S.Controlled N p P.c P.M := by
  filter_upwards [Scheme.scales Unit P.J P.positive P.density P.limit] with N hN
  intro V S hj ht p hp hu
  let g : Gauge Unit := ⟨fun _ _ => 0,fun _ _ => le_rfl,fun _ => rfl,
    fun _ _ => rfl,fun _ _ _ => by simp⟩
  let R : Scheme Unit := ⟨g,S.base,S.height,S.width,S.levels,S.large,S.above,S.below⟩
  exact hN R hj ht p hp hu

end Calibration

end Selection

end LinearCycles.Pieces
end
