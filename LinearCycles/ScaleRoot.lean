module

public import LinearCycles.TrimmedAtom

/-! Round to a common base for all the powers used in the window. Keep the degree as a variable so that large exponents stay symbolic. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}

def cutRoot (B R : ℕ) := Nat.findGreatest (fun k => k^B ≤ R) R

theorem root_le (hb : 0 < B) : (cutRoot B R)^B ≤ R :=
  Nat.findGreatest_spec (P := fun k => k^B ≤ R) (Nat.zero_le R) (by simp [zero_pow hb.ne'])

theorem le_root (hb : 0 < B) (ht : t^B ≤ R) : t ≤ cutRoot B R := by
  have h : t ≤ R := by
    rcases Nat.eq_zero_or_pos t with he|he
    · omega
    exact (le_self_pow₀ he hb.ne').trans ht
  exact Nat.le_findGreatest h ht

theorem root_upper (hb : 0 < B) : R < (cutRoot B R + 1)^B :=
  lt_of_not_ge fun h => Nat.not_succ_le_self _ (le_root hb h)

theorem root_large (hb : 0 < B) (n : ℕ) : ∀ᶠ R in atTop, n ≤ cutRoot B R := by
  filter_upwards [eventually_ge_atTop (n^B)] with R h
  exact le_root hb h

theorem log_root (hr : 0 < R) (hu : R < (t+1)^B) (ht : 1 ≤ t) :
    log R ≤ 4 * B * √(t:ℝ) := by
  have hn : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by linarith
  have hw : (R:ℝ) ≤ ((t:ℝ)+1)^B := by exact_mod_cast hu.le
  have hv : (t:ℝ)+1 ≤ (2*√(t:ℝ))^2 := by
    rw [mul_pow,sq_sqrt hp.le]
    linarith
  have hl := log_le_log (by positivity : (0:ℝ) < R) (hw.trans (pow_le_pow_left₀ (by positivity) hv B))
  rw [log_pow,log_pow] at hl
  have he := log_le_sub_one_of_pos (by positivity : 0 < 2*√(t:ℝ))
  exact hl.trans (by
    push_cast
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) B),
      Nat.cast_nonneg (α := ℝ) B])

theorem small_log (hb : 0 < B) (hr : 0 < R) (ht : t = cutRoot B R)
    (hl : (4*10^24*(C+12)*B)^2 ≤ t) :
    log ((R:ℝ)^(C+12)) ≤ (t:ℝ)/10^24 := by
  have hp : 0 < 4*10^24*(C+12)*B := by positivity
  have hn : 1 ≤ t := le_trans (by exact Nat.pow_pos hp) hl
  have hu : 4*10^24*((C:ℝ)+12)*B ≤ √(t:ℝ) := by
    rw [le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hl
  have hx := log_root hr (show R < (t+1)^B by rw [ht]; exact root_upper hb) hn
  rw [log_pow,Nat.cast_add]
  push_cast
  have hv := mul_le_mul_of_nonneg_right hu (sqrt_nonneg (t:ℝ))
  rw [← sq,sq_sqrt (by positivity)] at hv
  linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (C:ℝ)+12)]

end LinearCycles.Pieces
end
