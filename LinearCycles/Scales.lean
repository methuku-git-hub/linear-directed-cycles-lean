module

public import LinearCycles.Balls

public section
open DirectedCycles
namespace LinearCycles

/-- A cubic upper bound at a fixed scale forces a tripling step with
factor 27. The shift by one pays for the integer division by three. -/
theorem tripling_scale (β : ℕ → ℕ) (hmono : Monotone β) (hpos : ∀ n, 1 ≤ β n)
    (s N : ℕ) (hN : 1 ≤ N) (hsmall : β s * (3*N)^3 ≤ s^3) :
    ∃ m, N ≤ m ∧ 3*m ≤ s ∧ β (3*m) ≤ 27 * β m := by
  by_contra! h
  have growth : ∀ n, n ≤ s → (n+1)^3 ≤ β n * (3*N)^3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases ht : n < 3*N
      · exact (Nat.pow_le_pow_left ht 3).trans (Nat.le_mul_of_pos_left _ (hpos n))
      have he := ih (n/3) (by omega) (by omega)
      have hstep := (h (n/3) (by omega) (by omega)).le.trans (hmono (by omega : 3*(n/3) ≤ n))
      calc
        (n+1)^3 ≤ (3*(n/3+1))^3 := Nat.pow_le_pow_left (by omega) _
        _ = 27 * (n/3+1)^3 := by rw [mul_pow]; norm_num
        _ ≤ 27 * (β (n/3) * (3*N)^3) := Nat.mul_le_mul_left _ he
        _ ≤ β n * (3*N)^3 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hstep
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self s) (by decide : 3 ≠ 0)).not_ge
    ((growth s le_rfl).trans hsmall)

/-- Enough space for the cube, using the same absolute threshold for all s. -/
theorem cube_scale (u B d s : ℕ) (hd : 1 ≤ d) (hs : 12*d ≤ s)
    (h : u * (B * (12*d)^3) < s^3) :
    let t := s / (6*d)
    1 ≤ t ∧ 6*d*t ≤ s ∧ u * B < t^3 := by
  let t := s / (6*d)
  have hl : 6*d*t ≤ s := Nat.mul_div_le s (6*d)
  have hu : s < 6*d*(t+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 6*d)).mp (Nat.lt_succ_self t)
  have hp : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0 < 6*d)).mpr (by omega)
  refine ⟨hp, hl, ?_⟩
  have hs' : s ≤ t * (12*d) := by nlinarith
  have hh := h.trans_le (Nat.pow_le_pow_left hs' 3)
  rw [← mul_assoc, mul_pow t] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

end LinearCycles
