module

public import LinearCycles.DistanceDecay

/-! Combine the short range cap and the long range tail, keeping four powers of decay at each root. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
open Pieces (psi)

theorem scale_cancel (h : ℕ) :
    scaleCost h ^ 2 * psi h ^ 4 = 1 := by
  rw [scaleCost,inv_pow,← pow_mul]
  exact inv_mul_cancel₀ (pow_ne_zero _ psi_range.1.ne')

theorem decay_split {h l : ℕ} :
    psi (max h l : ℕ) ^ 8 ≤ psi h ^ 4 * psi l ^ 4 := by
  rw [show 8 = 4 + 4 from rfl,pow_add]
  have hp := (psi_range (u := (max h l:ℕ))).1
  exact mul_le_mul
    (pow_le_pow_left₀ hp.le (psi_anti (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_max_left h l))) 4)
    (pow_le_pow_left₀ hp.le (psi_anti (Nat.cast_nonneg _) (Nat.cast_le.mpr (le_max_right h l))) 4)
    (pow_nonneg hp.le _) (pow_nonneg psi_range.1.le _)

theorem scale_far {h : ℕ} {t : ℝ} (he : (h:ℝ) ≤ t) :
    scaleCost h ^ 2 * exp (-t/2) ≤ decayCost * psi h ^ 8 * psi t := by
  have hp := (psi_range (u := t)).1
  have hc := zero_le_one.trans decay_large
  calc
    _ ≤ scaleCost h ^ 2 * (decayCost * (psi h ^ 12 * psi t)) := by
      refine mul_le_mul_of_nonneg_left ((psi_far ((Nat.cast_nonneg _).trans he)).trans ?_) (sq_nonneg _)
      rw [pow_succ (psi t) 12]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hp.le (psi_anti (Nat.cast_nonneg _) he) _) hp.le) hc
    _ = (scaleCost h ^ 2 * psi h ^ 4) * (decayCost * psi h ^ 8 * psi t) := by ring
    _ = _ := by rw [scale_cancel,one_mul]

theorem two_root_decay {h l H : ℕ} {θ t e w : ℝ} (hp : 0 ≤ θ) (ht : 0 ≤ t) (hn : 0 ≤ e)
    (hh : max h l ≤ H) (hm : ((max h l : ℕ):ℝ) = 0 ∨ 16 ≤ ((max h l : ℕ):ℝ))
    (hc : w ≤ θ * psi (max h l:ℕ) ^ 17)
    (hf : 16*((max h l:ℕ):ℝ) < t →
      w ≤ scaleCost (max h l) ^ 2 * (θ * exp (-t/2) + e)) :
    w ≤ decayCost * θ * psi h ^ 4 * psi l ^ 4 * psi t + scaleCost H ^ 2 * e := by
  let m := max h l
  have hq := (psi_range (u := m)).1
  have hk := (psi_range (u := t)).1
  have hd := zero_le_one.trans decay_large
  have hmain : θ * (decayCost * psi m ^ 8 * psi t) ≤
      decayCost * θ * psi h ^ 4 * psi l ^ 4 * psi t := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left decay_split hd) hk.le) hp).trans_eq ?_
    ring
  rcases le_or_gt t (16*(m:ℝ)) with he|he
  · refine hc.trans (le_add_of_le_of_nonneg (le_trans ?_ hmain) (by positivity))
    refine mul_le_mul_of_nonneg_left ?_ hp
    change psi m ^ 17 ≤ _
    rw [show 17 = 8+9 from rfl,pow_add]
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) decay_large)
      (psi_near ht hm he) (by positivity) (by positivity)
  · have hh' : (m:ℝ) ≤ t := by linarith only [he,Nat.cast_nonneg (α := ℝ) m]
    refine (hf he).trans ?_
    rw [mul_add,mul_left_comm]
    exact add_le_add ((mul_le_mul_of_nonneg_left (scale_far hh') hp).trans hmain)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (scale_pos _).le (scale_mono hh) 2) hn)

end Scheme

end LinearCycles.ListChoice
end
