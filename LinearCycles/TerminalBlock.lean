module

public import LinearCycles.RetainedRow
public import LinearCycles.IsolateBlock

/-! Isolate a block with nonempty prefix in a terminal word. The suffix
may be empty. Keeping the prefix separate also permits a fixed starting vertex. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {ε p : ℝ} {i j : ℕ} {G : List A → ℝ}
variable (hi : 0 < i) (hj : i < j) (hj' : j ≤ n)
include hi hj hj'

omit [Fintype V] in
theorem terminal_three {x : List A} (hx : x.length = n) :
    D.reject x ≤ weight D.test (part x 0 i) * weight D.test (part x i j) *
      weight D.test (part x j n) := by
  have h := strict_upper D.test_unit hi (hj.trans_le (hj'.trans_eq hx.symm))
  rw [hx] at h
  have hh := mass_upper (f := factors D.test x) (fun _ => D.test_unit _) hj.le hj'
  have he : weight D.test (part x i n) ≤
      weight D.test (part x i j) * weight D.test (part x j n) := by
    rw [weight_part _ _ (hj.le.trans hj') hx.ge,weight_part _ _ hj.le (hj'.trans_eq hx.symm),
        weight_part _ _ hj' hx.ge]
    exact hh
  unfold reject pre
  refine (sub_le_self _ (weight_mem D.test_unit _).1).trans
    ((mul_le_of_le_one_right (strict_mem D.test_unit _).1 (D.unit _).2).trans (h.trans ?_))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (weight_mem D.test_unit _).1

variable (hb : D.Before ε n) (he : ε ≤ 1/2)
    (hs : ∀ a, 0 < a → a < n → (1-ε)*D.sigma a * D.sigma (n-a) ≤ D.provisional n)
include hb he hs

omit [Fintype V] in
theorem terminal_product :
    D.sigma i * D.sigma (j-i) * D.sigma (n-j) ≤ 4*D.provisional n := by
  have ht (k) : 0 ≤ D.sigma k := total_nonneg _ D.test_unit _
  have hh := isolate D.law D.test_unit he (hb (n-i) (by omega)).2 (by omega : j-i ≤ n-i)
  rw [show n-i-(j-i)=n-j by omega] at hh
  change D.sigma (j-i)*D.sigma (n-j) ≤ 2*D.sigma (n-i) at hh
  have hv := hs i hi (by omega)
  linarith [mul_le_mul_of_nonneg_left hh (ht i),
    mul_le_mul_of_nonneg_right he (mul_nonneg (ht i) (ht (n-i)))]

omit [Fintype V] in
theorem terminal_test (hn : 0 < D.removed n) (hp : 0 ≤ p)
    (hG : ∀ x, 0 ≤ G x) (hg : avg D.law (j-i) (insertTest D.test G) ≤ D.sigma (j-i)*p) :
    (D.terminalLaw n).mean (fun z => G (part (List.ofFn z) i j)) * D.removed n ≤
      4*D.provisional n*p := by
  have hv : (D.terminalLaw n).mean (fun z => G (part (List.ofFn z) i j)) * D.removed n =
      avg D.law n (fun x => D.reject x * G (part x i j)) := by
    simp only [Law.mean,avg,D.terminal_density (by omega : 0 < n) hn,Finset.sum_mul,
      div_mul_eq_mul_div,div_mul_cancel₀ _ hn.ne',mul_assoc]
  rw [hv]
  refine le_trans (b := D.sigma i * avg D.law (j-i) (insertTest D.test G) * D.sigma (n-j)) ?_ ?_
  · unfold sigma total
    rw [← avg_triple D.law _ _ _ hj.le hj']
    apply avg_mono
    intro x hx
    exact (mul_le_mul_of_nonneg_right (D.terminal_three hi hj hj' hx) (hG _)).trans_eq
      (by unfold insertTest; ring)
  have ht (k) : 0 ≤ D.sigma k := total_nonneg _ D.test_unit _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (ht i)) (ht (n-j))).trans
    (by linarith [mul_le_mul_of_nonneg_right (D.terminal_product hi hj hj' hb he hs) hp])

end LinearCycles.Intervals.Model
end
