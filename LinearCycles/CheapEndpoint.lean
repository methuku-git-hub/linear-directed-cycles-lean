module

public import LinearCycles.UntilStop

/-! Endpoint estimates on low-tax words at a strictly earlier length.
An endpoint above the cutoff has no surviving word of that type. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {ε t : ℝ}

def atEnd (F : List A → V) (w : List A → ℝ) (v : V) (x : List A) :=
  if F x = v then w x else 0

def cheap (t : ℝ) (x : List A) := if D.tax x ≤ t then weight D.test x else 0

omit [Fintype V] in
theorem cheap_nonneg (t : ℝ) (x : List A) : 0 ≤ D.cheap t x := by
  unfold cheap; split
  · exact (weight_mem D.test_unit _).1
  exact le_rfl

omit [Fintype V] in
theorem pre_upper {x : List A} (hx : 0 < x.length) :
    weight D.test x ≤ D.pre D.test x := by
  rw [weight_factor _ hx,pre,mul_comm,D.test_eq x]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (D.unit _).1 (screen_mem _ _ _).2)
    (strict_mem D.test_unit _).1

omit [Fintype V] in
theorem observed_small {x : List A} (hx : 0 < x.length) (hh : D.cheap t x ≠ 0) :
    D.observed D.test x.length (D.last x) ≤ exp (t-D.score x.length) := by
  unfold cheap at hh
  split at hh
  next he =>
    rw [weight_factor _ hx] at hh
    have h := left_ne_zero_of_mul hh
    rw [D.test_eq] at h
    have hu := screen_positive (by linarith) (right_ne_zero_of_mul h)
    rw [mul_comm,← lt_div_iff₀ (exp_pos _),← exp_sub] at hu
    exact hu.le.trans (exp_le_exp.mpr (by linarith))
  exact False.elim (hh rfl)

omit [Fintype V] in
theorem cheap_bound (hk : 2 ≤ k) (hk' : k < n) (hb : D.Before ε n)
    (he : ε ≤ 1/2) (t : ℝ) (v : V) :
    avg D.law k (atEnd D.last (D.cheap t) v) ≤
      2 * exp (t-D.score k) * D.sigma k := by
  obtain ⟨hp,hj⟩ := hb k hk'
  by_cases h : D.observed D.test k v ≤ exp (t-D.score k)
  · have h₁ : D.sigma k ≤ D.provisional k :=
      avg_mono D.law fun x hx => D.pre_upper (by omega)
    have h₂ : D.provisional k ≤ 2 * D.sigma k :=
      (D.prior_upper (by decide : 0 < 1) (by omega : 1 < k)).trans
        (isolate D.law D.test_unit he hj (by omega : 1 ≤ k))
    unfold observed at h
    have ha := (div_le_iff₀ (hp.trans_le h₁)).mp h
    refine le_trans ?_ (ha.trans ((mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans_eq (by ring)))
    apply avg_mono
    intro x hx
    unfold atEnd cheap
    split_ifs
    · exact D.pre_upper (by omega)
    · exact (D.pre_unit _).1
    exact le_rfl
  have hu : avg D.law k (atEnd D.last (D.cheap t) v) = 0 := by
    rw [← avg_const D.law k 0]
    refine avg_congr D.law fun x hx => ?_
    unfold atEnd
    split
    next hv =>
      by_contra hn
      have ha := D.observed_small (by omega : 0 < x.length) hn
      rw [hx,hv] at ha
      exact h ha
    rfl
  rw [hu]
  positivity

end LinearCycles.Intervals.Model
end
