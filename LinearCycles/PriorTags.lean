module

public import LinearCycles.ShortLengths

/-! The expected tag sum before testing the information score, including at
the last length. A single specified tag costs at most eight times its raw mean. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {X : Digraph V} {e : V} {ε ρ : ℝ} {N u : ℕ} {r s : ℕ → ℝ}
variable {tag : A → ℕ}

def rawMean (P : Law A) (tag : A → ℕ) := P.mean fun a => (tag a:ℝ)

def readTag (tag : A → ℕ) (x : List A) : ℝ :=
  match x with
  | [a] => tag a
  | _ => 0

theorem rawMean_nonneg (P : Law A) (tag : A → ℕ) : 0 ≤ rawMean P tag :=
  P.ge_zero fun _ => by positivity

omit [Fintype A] in
theorem readTag_nonneg (tag : A → ℕ) (x : List A) : 0 ≤ readTag tag x := by
  unfold readTag; split <;> simp

omit [Fintype A] in
theorem inspect_tag (tag : A → ℕ) (i : ℕ) (x : List A) :
    inspect (readTag tag) 1 0 {i} x = atTag tag x i := by
  rw [inspect,prod_singleton,Nat.sub_zero]
  unfold atTag
  generalize part x i (i+1) = z
  cases z with
  | nil => simp [readTag]
  | cons a t => cases t <;> simp [readTag]

variable {D} (h₁ : ∀ x, x.length = 1 → D.test x = 1)

omit [Fintype V] in
theorem readTag_avg (h₁ : ∀ x, x.length = 1 → D.test x = 1) (tag : A → ℕ) :
    avg D.law 1 (insertTest D.test (readTag tag)) = D.sigma 1 * rawMean D.law tag := by
  rw [D.sigma_one h₁,one_mul,singleton_avg]
  apply Law.congr
  intro a _
  rw [insertTest,weight_factor _ (by simp),D.strict_one (by simp),h₁ _ (by simp),one_mul,one_mul]
  rfl

include h₁

omit [Fintype V] in
theorem single_tag (hb : D.Before ε n) (he : ε ≤ 1/2) (hn : 2 ≤ n)
    (hj : ∀ i, 0 < i → i < n → (1-ε)*D.sigma i * D.sigma (n-i) ≤ D.provisional n)
    (tag : A → ℕ) (i : ℕ) (hi : i < n) :
    avg D.law n (fun x => D.pre D.test x * atTag tag x i) ≤
      8*rawMean D.law tag * D.provisional n := by
  have ht := rawMean_nonneg D.law tag
  have hu := strict_joint D.law D.test_unit he (fun i hi => (hb i hi).2)
    (by decide : 0 < 1) (by omega : 1 < n) ht (readTag_nonneg tag) (readTag_avg h₁ tag).le
    (S := {i}) (by simpa using hi)
  simp only [inspect_tag,card_singleton,pow_one] at hu
  have hv : D.sigma 1 * D.sigma (n-1) ≤ 2*D.provisional n := by
    have hp : 0 ≤ D.sigma 1 * D.sigma (n-1) :=
      mul_nonneg (total_nonneg _ D.test_unit _) (total_nonneg _ D.test_unit _)
    linarith [hj 1 (by decide) (by omega),mul_le_mul_of_nonneg_right he hp]
  refine le_trans ?_ (hu.trans ?_)
  · exact avg_mono _ fun x _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (strict_mem D.test_unit _).1 (D.unit _).2) (by positivity)
  change 4*rawMean D.law tag * D.sigma 1 * D.sigma (n-1) ≤ _
  linarith [mul_le_mul_of_nonneg_left hv ht]

omit [Fintype V] in
theorem prior_mean (hb : D.Before ε n) (he : ε ≤ 1/2) (hn : 2 ≤ n)
    (hj : ∀ i, 0 < i → i < n → (1-ε)*D.sigma i * D.sigma (n-i) ≤ D.provisional n)
    (hp : 0 < D.provisional n) (ht : D.tax = taxSum tag) :
    (D.prior hp).mean (fun x => D.tax (List.ofFn x)) ≤ (n:ℝ)*(8*rawMean D.law tag) := by
  have ha (i : ℕ) (hi : i ∈ range (n-1)) :
      (D.prior hp).mean (fun x => (atTag tag (List.ofFn x) i:ℝ)) ≤ 8*rawMean D.law tag := by
    simp only [Law.mean,prior,div_mul_eq_mul_div,← sum_div,mul_assoc]
    exact (div_le_iff₀ hp).mpr (single_tag h₁ hb he hn hj tag i (by have := mem_range.mp hi; omega))
  simp only [ht,taxSum,List.length_ofFn]
  rw [Law.sum]
  refine (sum_le_sum ha).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1)
    (mul_nonneg (by norm_num) (rawMean_nonneg _ _))

end LinearCycles.Intervals.Model
end
