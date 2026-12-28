module

public import LinearCycles.WalkScaleChoice

/-! Pay the entire slot multiplicity and the information tail before
choosing the order or the orbit law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real
variable {α ε : ℝ} {H m b C u L : ℕ}

theorem slot_count (hu : 1 ≤ u) :
    (↑((u^60+3)^2:ℕ) : ℝ) ≤ 16*(u:ℝ)^120 := by
  have hp : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hs : (1:ℝ) ≤ (u:ℝ)^60 := one_le_pow₀ hp
  push_cast
  calc
    _ ≤ (4*(u:ℝ)^60)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by ring

variable (h : Wide α ε u)
include h

theorem Wide.decay : exp (-(α*gapStart u)/1000) ≤ ((u:ℝ)^121)⁻¹ := by
  have hu : 0 < (u:ℝ) := by exact_mod_cast h.pos
  have he : exp (121 * log u) = (u:ℝ)^121 := by
    simpa only [Nat.cast_ofNat,exp_log hu] using exp_nat_mul (log u) 121
  rw [← he,← exp_neg,exp_le_exp]
  have hg : (40 * log u)^2 ≤ (gapStart u:ℝ) := Nat.le_ceil _
  have hl : 0 ≤ log u := by linarith [h.log_big.1]
  linarith [mul_le_mul_of_nonneg_left hg h.alpha.le,mul_le_mul_of_nonneg_right h.log_big.2 hl]

theorem Wide.tail : tailCharge α (gapStart u) ((u^60+3)^2) ≤ ε/12 := by
  have hu : 0 < (u:ℝ) := by exact_mod_cast h.pos
  have ha := h.alpha
  unfold tailCharge
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (slot_count h.pos) (by norm_num : (0:ℝ) ≤ 24))
    (by positivity : 0 ≤ (1000/α)^3)) h.decay (exp_pos _).le (by positivity)) ?_
  calc
    _ = 384*(1000/α)^3 / u := by field_simp; ring
    _ ≤ _ := (div_le_iff₀ hu).mpr (by linarith [h.charge])

theorem Wide.short : 1 ≤ shortEnd u ∧ 1/(shortEnd u:ℝ) ≤ ε/12 := by
  have hs := h.min_length.1.trans h.min_length.2
  have ht : 1 ≤ shortEnd u := by omega
  have hu : u ≤ 5*shortEnd u := by
    have hh := h.linear.2
    unfold shortEnd at *
    omega
  have he : 1 ≤ 1000/α := (le_div_iff₀ h.alpha).mpr (by linarith [h.upper])
  have hx : (u:ℝ) ≤ 5*(shortEnd u:ℝ) := by exact_mod_cast hu
  refine ⟨ht,(div_le_iff₀ (show (0:ℝ) < shortEnd u by exact_mod_cast ht)).mpr ?_⟩
  linarith [one_le_pow₀ (n := 3) he,h.charge,mul_le_mul_of_nonneg_left hx h.eps.le]

theorem Wide.cap_size {d : ℝ} (hd : exp ((u:ℝ)^40) ≤ d) :
    2*d⁻¹ ≤ exp (-(2*shortEnd u+1:ℝ)) := by
  have hp : 0 < d := (exp_pos _).trans_le hd
  have hq : (4:ℝ)*shortEnd u ≤ (u:ℝ)^40 := by
    exact_mod_cast (show 4*shortEnd u ≤ u^40 by unfold shortEnd; omega)
  have he : (1:ℝ) ≤ shortEnd u := by exact_mod_cast h.short.1
  rw [exp_neg,← div_eq_mul_inv,← one_div,div_le_div_iff₀ hp (exp_pos _),one_mul]
  refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ exp 1 by linarith [add_one_le_exp 1])
    (exp_pos _).le).trans (le_trans ?_ hd)
  rw [← exp_add,exp_le_exp]
  linarith

theorem Wide.order {n : ℕ} (hn : exp ((u:ℝ)^40) ≤ n) : 20 ≤ α*n := by
  have hc : log u ≤ (u:ℝ)^40 :=
    h.linear.1.trans (by exact_mod_cast h.linear.2)
  have hu : log u ≤ (n:ℝ) := by linarith [add_one_le_exp ((u:ℝ)^40)]
  exact le_trans (by linarith [h.log_big.2] : 20 ≤ α*log u)
    (mul_le_mul_of_nonneg_left hu h.alpha.le)

end LinearCycles.Pieces
end
