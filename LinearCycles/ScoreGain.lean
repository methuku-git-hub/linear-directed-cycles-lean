module

public import LinearCycles.ScoreSlope

/-! A successful predecessor test leaves a large score difference after the short intervening walk and the linear tilt are paid for. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}
variable {m j l : ℕ}

theorem score_gain (ht : 100 ≤ (t:ℝ)) (ha : α ≤ 1)
    (hm : t^100 ≤ m) (hj : t^25 ≤ j) (hj' : j ≤ t^50) (hl : l ≤ t^2) :
    score α (m+j) - score α m + (powers t).incline * j + (t:ℝ)^6 + (t:ℝ)^19 ≤ score α (j-l) := by
  have hp : 0 < (t:ℝ) := by linarith
  have hn : 1 ≤ (t:ℝ) := by linarith
  have ht' : 1 ≤ t := by exact_mod_cast hn
  have hx : l ≤ j := hl.trans ((Nat.pow_le_pow_right ht' (by decide : 2 ≤ 25)).trans hj)
  have h₁ := score_slope (by positivity : 0 < (t:ℝ)^10)
    (by rw [← pow_mul]; exact_mod_cast hm : ((t:ℝ)^10)^10 ≤ (m:ℝ)) α j
  have h₂ := score_from_below (by positivity : 0 < (t:ℝ)^5)
    (by rw [← pow_mul]; exact_mod_cast (Nat.sub_le j l).trans hj' :
      ((j-l:ℕ):ℝ) ≤ ((t:ℝ)^5)^10) α
  rw [Nat.cast_sub hx,sub_div] at h₂
  have hv : (t:ℝ)^20 ≤ j/(t:ℝ)^5 := by
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact_mod_cast hj
  have hw : 4*(j/(t:ℝ)^10) ≤ j/(t:ℝ)^5 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have he : 4 ≤ (t:ℝ)^5 := by linarith [le_self_pow₀ hn (by decide : (5:ℕ) ≠ 0)]
    linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (j:ℝ)*(t:ℝ)^5)]
  have hy : (powers t).incline*j ≤ j/(t:ℝ)^10 := by
    change 1/(100*(t:ℝ)^10)*j ≤ _
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [pow_pos hp 10])
  have hs : (l:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast hl
  have hd := div_le_self (Nat.cast_nonneg (α := ℝ) l) (one_le_pow₀ (n := 5) hn)
  have hc := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) l) ha
  have h₃ := pow_le_pow_right₀ hn (by decide : 2 ≤ 19)
  have h₄ := pow_le_pow_right₀ hn (by decide : 6 ≤ 19)
  have h₅ := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (t:ℝ)^19)
  linarith [pow_pos hp 19]

end LinearCycles.Pieces
end
