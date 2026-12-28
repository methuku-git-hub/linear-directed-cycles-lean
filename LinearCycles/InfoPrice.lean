module

public import LinearCycles.RetainedParts

/-! Use the provisional endpoint row as a subprobability, even before proving positive survival at the specified length. The tax-adjusted price majorizes a failed information test. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {x : List A}

def price (x : List A) := exp (D.score x.length - D.tax x)
def guessRow (n : ℕ) := D.observed D.test n

omit [Fintype V] in
theorem price_nn (x : List A) : 0 ≤ D.price x := (exp_pos _).le

omit [Fintype V] in
theorem guess_nn (n : ℕ) (v : V) : 0 ≤ D.guessRow n v := by
  unfold guessRow observed
  refine div_nonneg (avg_nonneg _ ?_) (avg_nonneg _ fun _ _ => (D.pre_unit _).1)
  intro y _
  split
  · exact (D.pre_unit _).1
  exact le_rfl

theorem guess_sum (n : ℕ) : ∑ v, D.guessRow n v ≤ 1 := by
  unfold guessRow observed
  rw [← sum_div,← avg_sum]
  have he : avg D.law n (fun x => ∑ v, if D.last x = v then D.pre D.test x else 0) =
      D.preSum D.test n := avg_congr _ fun x _ => by simp
  rw [he]
  by_cases hp : D.preSum D.test n = 0
  · simp [hp]
  rw [div_self hp]

omit [Fintype V] in
theorem price_failure (he : D.early x = 1) (hf : D.test x ≠ 1) :
    1 ≤ exp (D.score x.length + 1 - D.tax x)*D.guessRow x.length (D.last x) := by
  rw [D.test_eq,he,one_mul] at hf
  have hh := screen_loss (by linarith : D.score x.length < D.score x.length + 1) hf
  have hv := mul_le_mul_of_nonneg_left hh.le (exp_pos (D.score x.length+1)).le
  rw [← exp_add,add_neg_cancel,exp_zero,← mul_assoc,← exp_add,← sub_eq_add_neg] at hv
  exact hv

end LinearCycles.Intervals.Model
end
