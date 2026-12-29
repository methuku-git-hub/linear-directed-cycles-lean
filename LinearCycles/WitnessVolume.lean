module

public import LinearCycles.WitnessScale

/-! The degree dominates the square of the record height, so even the smallest nonempty descriptor has a long witness. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Real Filter Cascade
variable {N k n : ℕ}

namespace WitnessScale
variable (a : WitnessScale N k)
include a

theorem one : (1:ℝ) ≤ N := by linarith [a.large]

theorem big : 10^18 ≤ height N :=
  le_trans (by linarith [a.large]) (le_self_pow₀ a.one (by decide : 15 ≠ 0))

theorem volume : 10^24 * height N * height N ≤ degreeScale N := by
  calc
    _ ≤ (N:ℝ) * height N * height N := by
      have hp : 0 ≤ height N := by unfold height; positivity
      gcongr
      exact a.large
    _ = (N:ℝ)^31 := by unfold height; ring
    _ ≤ _ := pow_le_pow_right₀ a.one (by decide : 31 ≤ 100)

theorem gap : 12*height N ≤ degreeScale N := by
  refine le_trans ?_ a.volume
  have hh := a.big
  nlinarith

theorem batch : 1 ≤ 2*tiny (degreeScale N) := by
  have hd : (N:ℝ) ≤ degreeScale N := le_self_pow₀ a.one (by decide : 100 ≠ 0)
  unfold tiny
  linarith [a.large]

theorem margin : (9+3*rootRate N)+7 ≤ 20*rootRate N := by linarith [a.rate]

end WitnessScale

end LinearCycles.Sampling
end
