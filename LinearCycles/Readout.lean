module

public import LinearCycles.RecordChoice

/-! Estimates from a sparse cut record. Only rounded weights and
the sampled center (or a blank) enter the two readout functions. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Record
open Finset Real Law
open scoped Classical

variable {V : Type} [Fintype V]

def opposite (d : Prop) (z : ℝ) := if d then 1-z else z

structure Contribution {t : ℝ} (s : Slot V t) (w : ℝ) (u : V → ℝ) (z : ℝ) : Prop where
  Wlo : 0 ≤ w
  Whi : w ≤ 12
  Ulo : ∀ j, 0 ≤ u j
  Uhi : ∀ j, u j ≤ 1
  range : (∑ j, s.g j * u j) ≤ s.B*w
  error : |(∑ j, s.g j * u j) - opposite s.bit z * (s.B*w)| ≤ s.B*w/200

variable {t : ℝ} {s : Slot V t} {w : ℝ} {u : V → ℝ} {z : ℝ}

namespace Contribution

theorem average (h : Contribution s w u z) :
    s.law.mean (price w u) ≤ 2*t*(s.B*w) := by
  rw [price_mean]
  linarith [mul_le_mul_of_nonneg_left h.range s.rate]

theorem bias (h : Contribution s w u z) :
    |s.law.mean (Y s.bit w u) - z * s.law.mean (W w)| ≤ t*(s.B*w)/200 := by
  rw [Y_mean,W_mean]
  have he := mul_le_mul_of_nonneg_left h.error s.rate
  conv_lhs at he => lhs; rw [← abs_of_nonneg s.rate]
  rw [← abs_mul] at he
  by_cases hb : s.bit
  · rw [ite_eq_left hb,abs_sub_comm]
    simp only [opposite,ite_eq_left hb] at he
    convert he using 2 <;> ring
  rw [ite_eq_right hb]
  simp only [opposite,ite_eq_right hb] at he
  convert he using 2 <;> ring

theorem bound (h : Contribution s w u z) (x : Draw V) :
    |W w x| ≤ price w u x ∧ |Y s.bit w u x| ≤ price w u x ∧ price w u x ≤ 13 := by
  have hw : 0 ≤ W w x ∧ W w x ≤ 12 := by
    cases x <;> simp [W,present,h.Wlo,h.Whi]
  have hu : 0 ≤ U u x ∧ U u x ≤ 1 := by
    rcases x with _|(_|j)
    · simp [U]
    · simp [U]
    exact ⟨h.Ulo j,h.Uhi j⟩
  unfold price Y
  split <;> rw [abs_le,abs_le] <;> (repeat' apply And.intro) <;> linarith

end Contribution

def xTest (w : V → V → ℝ) (v a : V) := W (V := V) (w v a)
def yTest (d : V → Prop) (w : V → V → ℝ) (u : V → V → V → ℝ) (v a : V) :=
  Y (d a) (w v a) (u v a)

variable (S : V → Slot V t) (w' : V → V → ℝ) (u' : V → V → V → ℝ)

theorem avg_W (v : V) :
    avg S (xTest w' v) = t * ∑ a, (S a).B * w' v a := by
  unfold avg xTest
  rw [Finset.mul_sum]
  exact sum_congr rfl fun a _ => (W_mean _ _).trans (mul_assoc _ _ _)

theorem avg_error (v : V) (h : ∀ a, Contribution (S a) (w' v a) (u' v a) z) :
    |avg S (yTest (fun a => (S a).bit) w' u' v) - z * avg S (xTest w' v)| ≤
      avg S (xTest w' v)/200 := by
  rw [avg_W,avg,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib,Finset.sum_div]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro a _
  have he := (h a).bias
  rw [W_mean,mul_assoc t] at he
  exact he

theorem readout {x y X Y L z : ℝ} (hL : 0 < L) (hz : 0 ≤ z ∧ z ≤ 1)
    (hx : |x-X| ≤ L/100) (hy : |y-Y| ≤ L/100)
    (hX : X ≤ L) (hY : |Y-z*X| ≤ X/200) (hm : L/2 ≤ x) :
    |y/x-z| ≤ 1/20 := by
  have hx' : 0 < x := by linarith
  have he := mul_le_mul_of_nonneg_left hx hz.1
  rw [← abs_of_nonneg hz.1,← abs_mul,abs_of_nonneg hz.1] at he
  have h : |z*(x-X)| ≤ L/100 :=
    he.trans (mul_le_of_le_one_left (by positivity) hz.2)
  rw [div_sub' hx'.ne',abs_div,abs_of_pos hx',div_le_iff₀ hx',abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp hy).1,(abs_le.mp hy).2,(abs_le.mp hY).1,(abs_le.mp hY).2]

end LinearCycles.Record
end
