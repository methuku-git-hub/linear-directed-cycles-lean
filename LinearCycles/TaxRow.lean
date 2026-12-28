module

public import LinearCycles.RetainedRow

/-! A tax-weighted endpoint bound for every positive length before the terminal length, including one piece. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {ε : ℝ}

omit [Fintype V] in
theorem saved_all (hb : D.Before ε n) (he : ε ≤ 1/2)
    (h₁ : ∀ x, x.length = 1 → D.test x = 1)
    (hk : 0 < k) (hl : k < n) (v : V) :
    D.saved k v ≤ 2 * D.observed D.test k v := by
  by_cases hh : 2 ≤ k
  · exact D.saved_upper hh hl hb he v
  have hp : k = 1 := by omega
  subst k
  have hu : D.sigma 1 ≤ D.preSum D.test 1 :=
    avg_mono D.law fun x hx => D.pre_upper (by omega)
  have hv : D.preSum D.test 1 ≤ 1 :=
    (avg_mono D.law (g := fun _ => 1) (n := 1) fun _ _ => (D.pre_unit _).2).trans_eq
      (avg_const _ _ _)
  rw [D.sigma_one h₁] at hu
  rw [saved,D.sigma_one h₁,div_one,observed,le_antisymm hv hu,div_one]
  linarith [D.entry_nonneg 1 v,D.entry_upper (by decide : 0 < 1) v]

omit [Fintype V] in
theorem tax_value (hb : D.Before ε n) (he : ε ≤ 1/2)
    (h₁ : ∀ x, x.length = 1 → D.test x = 1) {x : List A}
    (hk : 0 < x.length) (hl : x.length < n) (hx : weight D.test x ≠ 0) :
    exp (-D.tax x) * D.saved x.length (D.last x) ≤ 2 * exp (-D.score x.length) := by
  have hu := D.observed_small (t := D.tax x) hk (by simpa [cheap] using hx)
  have hh := (D.saved_all hb he h₁ hk hl (D.last x)).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,show -D.tax x + (D.tax x - D.score x.length) = -D.score x.length by ring]

def taxed (x : List A) := weight D.test x * exp (-D.tax x)

omit [Fintype V] in
theorem taxed_nn (x : List A) : 0 ≤ D.taxed x := mul_nonneg (weight_mem D.test_unit _).1 (exp_pos _).le

omit [Fintype V] in
theorem taxed_row (htax : ∀ x, 0 ≤ D.tax x) (hb : D.Before ε n) (he : ε ≤ 1/2)
    (h₁ : ∀ x, x.length = 1 → D.test x = 1)
    (hk : 0 < k) (hl : k < n) (v : V) :
    avg D.law k (atEnd D.last D.taxed v) ≤ D.sigma k * (2*exp (-D.score k)) := by
  let r := D.saved k v
  let c := 2 * exp (-D.score k)
  have hp := (hb k hl).1
  have hr : 0 ≤ r := div_nonneg (D.entry_nonneg _ _) hp.le
  have hc : 0 ≤ c := by unfold c; positivity
  have hh : avg D.law k (atEnd D.last D.taxed v) * r ≤ D.entry k v * c := by
    rw [entry,← avg_scale_right,← avg_scale_right]
    apply avg_mono
    intro x hx
    unfold atEnd
    split
    next heq =>
      by_cases hv : weight D.test x = 0
      · simp [taxed,hv]
      have ht := D.tax_value hb he h₁ (by omega) (by omega) hv
      rw [hx,heq] at ht
      rw [taxed,mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (weight_mem D.test_unit _).1
    simp
  have hx : D.entry k v = D.sigma k * r := (mul_div_cancel₀ _ hp.ne').symm
  rcases hr.eq_or_lt with h|h
  · have hz : D.entry k v = 0 := by rw [hx,← h,mul_zero]
    refine le_trans (b := D.entry k v) ?_ (hz.trans_le (mul_nonneg hp.le hc))
    apply avg_mono
    intro x _
    unfold atEnd
    split
    · exact mul_le_of_le_one_right (weight_mem D.test_unit _).1
        (exp_le_one_iff.mpr (neg_nonpos.mpr (htax _)))
    exact le_rfl
  exact le_of_mul_le_mul_right (hh.trans_eq (by rw [hx]; unfold c; ring)) h

end LinearCycles.Intervals.Model
end
