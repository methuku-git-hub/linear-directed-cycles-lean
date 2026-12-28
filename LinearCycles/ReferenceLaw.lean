module

public import LinearCycles.StrictReference

/-! The terminal density is dominated pointwise by that of the split reference, with cost at most four times the ratio of provisional to rejected mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {ε c : ℝ}

omit [Fintype V] in
theorem split_bound (he : ε ≤ 1/2)
    (hs : ∀ a, 0 < a → a < n → (1-ε)*D.sigma a * D.sigma (n-a) ≤ D.provisional n)
    (hk : 0 < k) (hl : k < n) :
    D.sigma k * D.sigma (n-k) ≤ 2*D.provisional n := by
  have hh : 0 ≤ D.sigma k * D.sigma (n-k) :=
    mul_nonneg (total_nonneg _ D.test_unit _) (total_nonneg _ D.test_unit _)
  linarith [hs k hk hl,mul_le_mul_of_nonneg_right he hh]

omit [Fintype V] in
theorem reference_bound (he : ε ≤ 1/2) (hb : D.Before ε n)
    (hs : ∀ a, 0 < a → a < n → (1-ε)*D.sigma a * D.sigma (n-a) ≤ D.provisional n)
    (hk : 1 < k) (hl : k ≤ n) :
    D.referenceMass n k ≤ 4*D.provisional n := by
  rw [D.reference_eq hl]
  have hh := D.strict_split (by decide : 0 < 1) hk
  rcases hl.eq_or_lt with rfl|hlt
  · rw [Nat.sub_self,sigma,total_zero,mul_one]
    have hp : 0 ≤ D.provisional k := avg_nonneg D.law (fun _ _ => (D.pre_unit _).1)
    exact hh.trans ((D.split_bound he hs (by decide) hk).trans (by linarith))
  have hv := isolate D.law D.test_unit he (hb k hlt).2 hk.le
  change D.sigma 1 * D.sigma (k-1) ≤ 2 * D.sigma k at hv
  have ht : 0 ≤ D.sigma (n-k) := total_nonneg _ D.test_unit _
  linarith [mul_le_mul_of_nonneg_right (hh.trans hv) ht, D.split_bound he hs (by omega) hlt]

def referenceLaw (hp : 0 < D.referenceMass n k) : Law (Fin n → A) where
  mass x := (raw D.law n).mass x * D.referenceWeight n k (List.ofFn x) / D.referenceMass n k
  nonneg x := div_nonneg (mul_nonneg ((raw _ _).nonneg _) (D.reference_nn _ _ _)) hp.le
  norm := by rw [← sum_div]; exact div_self hp.ne'

omit [Fintype V] in
theorem reference_mean (hp : 0 < D.referenceMass n k) (f : List A → ℝ) :
    (D.referenceLaw hp).mean (fun z => f (List.ofFn z)) * D.referenceMass n k =
      avg D.law n (fun x => D.referenceWeight n k x * f x) := by
  simp only [Law.mean,referenceLaw,avg,Finset.sum_mul,div_mul_eq_mul_div,
    div_mul_cancel₀ _ hp.ne',mul_assoc]

omit [Fintype V] in
theorem reference_dominates (hd : 0 < D.removed n) (hk : 0 < k) (hn : k ≤ n)
    (hp : 0 < D.referenceMass n k) (hc : D.referenceMass n k ≤ c*D.removed n)
    (f : (Fin n → A) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (D.terminalLaw n).mean f ≤ c*(D.referenceLaw hp).mean f := by
  rw [Law.mean,Law.mean,Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf _)
  rw [D.terminal_density (hk.trans_le hn) hd,referenceLaw]
  dsimp only
  rw [← mul_div_assoc,div_le_div_iff₀ hd hp]
  have hh := D.reject_le (List.length_ofFn (f := z)) hk hn
  have ht := mul_nonneg ((raw D.law n).nonneg z) (D.reference_nn n k (List.ofFn z))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh ((raw D.law n).nonneg z)) hp.le).trans
    ((mul_le_mul_of_nonneg_left hc ht).trans_eq (by ring))

end LinearCycles.Intervals.Model
end
