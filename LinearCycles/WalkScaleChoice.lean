module

public import LinearCycles.TagChoice

/-! The squared logarithm cutoff and the fourth-part threshold.
These inequalities require only a large integer, independently of the graph. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real
variable {α ε : ℝ} {H m b C u L : ℕ}

def gapStart (u : ℕ) := ⌈(40 * log u)^2⌉₊
def shortEnd (u : ℕ) := u^40 / 4

structure Wide (α ε : ℝ) (u : ℕ) : Prop where
  alpha : 0 < α
  upper : α ≤ 1
  eps : 0 < ε
  small : ε ≤ 1/2
  large : 10^6 ≤ α^2 * log u
  charge : 4608*(1000/α)^3 ≤ ε*u

theorem wide_exists (ha : 0 < α) (ha' : α ≤ 1) (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ U, ∀ u ≥ U, Wide α ε u := by
  obtain ⟨U,hU⟩ := exists_nat_gt (max (exp (10^6/α^2)) (4608*(1000/α)^3 / ε))
  refine ⟨U,fun u hu => ⟨ha,ha',he,he',?_,?_⟩⟩
  · have hh := (le_max_left _ _).trans (hU.le.trans (by exact_mod_cast hu : (U:ℝ) ≤ u))
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact (le_log_iff_exp_le ((exp_pos _).trans_le hh)).mpr hh
  have hh := (le_max_right _ _).trans (hU.le.trans (by exact_mod_cast hu : (U:ℝ) ≤ u))
  rw [mul_comm ε]
  exact (div_le_iff₀ he).mp hh

variable (h : Wide α ε u)
include h

theorem Wide.log_big : 10^6 ≤ log u ∧ 10^6 ≤ α * log u := by
  have ha := h.alpha
  have hc := h.large
  have hp : 0 < log u := pos_of_mul_pos_right (by linarith : 0 < α^2 * log u) (by positivity)
  have hl := h.upper
  have ht : α^2 ≤ α := by nlinarith
  have hy := hc.trans (mul_le_mul_of_nonneg_right ht hp.le)
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hl hp.le],hy⟩

theorem Wide.pos : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (by
  intro he
  have hu := h.log_big.1
  rw [he,Nat.cast_zero,log_zero] at hu
  norm_num at hu)

theorem Wide.linear : log u ≤ (u:ℝ) ∧ u ≤ u^40 := by
  have hp : 0 < (u:ℝ) := by exact_mod_cast h.pos
  exact ⟨by linarith [log_le_sub_one_of_pos hp],le_self_pow₀ h.pos (by decide)⟩

theorem Wide.gap : log u ≤ gapStart u ∧ 6 ≤ gapStart u := by
  have hu := h.log_big.1
  have he : (40 * log u)^2 ≤ (gapStart u:ℝ) := Nat.le_ceil _
  have hl : log u ≤ gapStart u := by nlinarith
  exact ⟨hl,by exact_mod_cast (show (6:ℝ) ≤ gapStart u by linarith)⟩

theorem Wide.long (l : ℕ) (hl : gapStart u ≤ 3*l) : Long α l := by
  have ht := h.gap.1.trans (by exact_mod_cast hl : (gapStart u:ℝ) ≤ 3*l)
  have ha := h.alpha
  obtain ⟨hs,hb⟩ := h.log_big
  exact ⟨by exact_mod_cast (show (20:ℝ) ≤ l by linarith),
    by linarith [h.large,mul_le_mul_of_nonneg_left ht (sq_nonneg α)],
    by linarith [mul_le_mul_of_nonneg_left ht ha.le]⟩

theorem Wide.min_length : 6 ≤ gapStart u ∧ gapStart u ≤ shortEnd u := by
  have hl := h.log_big.1
  have hu : 0 < (u:ℝ) := by exact_mod_cast h.pos
  have hs := Real.pow_div_factorial_le_exp (log u) (by linarith : 0 ≤ log u) 3
  rw [exp_log hu] at hs
  norm_num [Nat.factorial] at hs
  have hg : (gapStart u:ℝ) < (40 * log u)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hx : (4:ℝ)*gapStart u ≤ u := by
    have he : 1 ≤ (log u)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (log u))]
  refine ⟨h.gap.2,(Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ?_⟩
  rw [mul_comm]
  exact le_trans (by exact_mod_cast hx) h.linear.2

end LinearCycles.Pieces
end
