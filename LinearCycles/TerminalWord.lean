module

public import LinearCycles.ShortLengths

/-! The terminal trajectory is the normalized difference of provisional
and retained measures. The raw fallback is used only off the active domain. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

def removed (n : ℕ) := D.provisional n - D.sigma n

def reject (x : List A) := D.pre D.test x - weight D.test x

def terminalLaw (n : ℕ) : Law (Fin n → A) :=
  if h : 0 < n ∧ 0 < D.removed n then
    { mass := fun x => (raw D.law n).mass x * D.reject (List.ofFn x) / D.removed n
      nonneg := fun x => div_nonneg (mul_nonneg ((raw D.law n).nonneg x)
        (sub_nonneg.mpr (D.pre_upper (by simpa using h.1)))) h.2.le
      norm := by
        rw [← sum_div,show (∑ x, (raw D.law n).mass x * D.reject (List.ofFn x)) =
            D.removed n from (raw D.law n).minus
              (fun x => D.pre D.test (List.ofFn x)) (fun x => weight D.test (List.ofFn x))]
        exact div_self h.2.ne' }
  else raw D.law n

omit [Fintype V] in
theorem terminal_density (hn : 0 < n) (hd : 0 < D.removed n) (z : Fin n → A) :
    (D.terminalLaw n).mass z = (raw D.law n).mass z * D.reject (List.ofFn z) / D.removed n := by
  rw [terminalLaw,dite_eq_left ⟨hn,hd⟩]

omit [Fintype V] in
theorem terminal_raw (hn : 0 < n) (hd : 0 < D.removed n) {z : Fin n → A}
    (hz : (D.terminalLaw n).mass z ≠ 0) :
    (raw D.law n).mass z ≠ 0 ∧ D.pre D.test (List.ofFn z) ≠ 0 := by
  rw [D.terminal_density hn hd] at hz
  obtain ⟨hu,_⟩ := div_ne_zero_iff.mp hz
  refine ⟨left_ne_zero_of_mul hu,fun he => ?_⟩
  apply right_ne_zero_of_mul hu
  exact sub_eq_zero.mpr (le_antisymm (he.trans_le (weight_mem D.test_unit _).1)
    (D.pre_upper (by simpa using hn)))

variable (hn : 0 < n) (hp : 0 < D.provisional n)
include hn hp

theorem removed_eq : D.removed n = D.provisional n * D.debit hp := by
  rw [removed,D.sigma_eq hn hp]; ring

theorem removed_pos (hd : 0 < D.debit hp) : 0 < D.removed n :=
  (D.removed_eq hn hp).symm ▸ mul_pos hp hd

theorem terminal_failed (hd : 0 < D.debit hp) (z : Fin n → A) :
    (D.terminalLaw n).mass z = (failed hd).mass z := by
  rw [D.terminal_density hn (D.removed_pos hn hp hd),D.removed_eq hn hp,reject,
    weight_factor _ (by simpa using hn),D.factor_eq hp]
  simp only [failed,prior,pre,debit] at hd ⊢
  field_simp

theorem terminal_score (hd : 0 < D.debit hp) {z : Fin n → A}
    (hz : (D.terminalLaw n).mass z ≠ 0) :
    -Real.log (D.observed D.test n (D.last (List.ofFn z))) + D.tax (List.ofFn z) <
      D.score n + 1 := by
  rw [D.terminal_failed hn hp hd] at hz
  have hh := failed_score hd hz
  rw [D.observed_eq] at hh
  exact hh

end LinearCycles.Intervals.Model
end
