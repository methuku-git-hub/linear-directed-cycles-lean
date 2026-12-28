module

public import LinearCycles.RatioTest

/-! Two-sided cancellation for the probability ratio of nested intervals.
The inner length may be arbitrarily close to the outer length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {i j : ℕ} {J ε : ℝ} {Q : V → ℝ} {U : List A → ℝ}

theorem surge_sum (hi : i ≤ j) (hj : j ≤ n) (hk : 0 < D.sigma (j-i))
    (hJ : 0 < J) (hc : ∀ v, 0 ≤ Q v) (hq : ∑ v, Q v = 1)
    (hu : ∀ x y z : List A, x.length = i → y.length = j-i → z.length = n-j →
      U (x++y++z) ≤ weight D.test x * weight D.test y * weight D.test z)
    (hs : D.Suffix (n-j)) :
    avg D.law n (fun z => U z * D.exceptional i j J Q z) ≤
      D.sigma i * D.sigma (j-i) * D.sigma (n-j) / J := by
  have hh := sum_le_sum (s := univ) fun v _ => D.surge_at hi hj hk hJ v (hc v) hu hs
  rw [← avg_sum,← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,← sum_div,hq] at hh
  refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
  apply avg_congr
  intro x hx
  simp [atEnd]

theorem normal_ratio (hi : i ≤ j) (hj : j ≤ n)
    (hb : D.Before ε (n+1)) (he : ε ≤ 1/2) (hJ : 0 < J) (hs : D.Suffix (n-j)) :
    avg D.law n (insertTest D.test (D.exceptional i j J (D.saved n))) ≤
      D.sigma n * (4/J) := by
  have hp := (hb n (by omega)).1
  have hq : ∑ v, D.saved n v = 1 := by
    unfold saved
    rw [← sum_div,D.entry_sum,div_self hp.ne']
  have hh := D.surge_sum (U := weight D.test) hi hj (hb _ (by omega)).1 hJ
    (fun v => div_nonneg (D.entry_nonneg _ _) hp.le) hq
    (fun x y z _ _ _ => (D.append_upper _ _).trans (mul_le_mul_of_nonneg_right
      (D.append_upper x y) (weight_mem D.test_unit z).1)) hs
  have ht := triple_total D.law D.test_unit he (fun m hm => (hb _ (by omega)).2) hi hj
  change D.sigma i * D.sigma (j-i) * D.sigma (n-j) ≤ 4*D.sigma n at ht
  exact hh.trans ((div_le_div_of_nonneg_right ht hJ.le).trans_eq (by ring))

theorem final_ratio (hi : 0 < i) (hj : i < j) (hn : j < n)
    (hb : D.Before ε n) (he : ε ≤ 1/2) (hJ : 0 < J)
    (hs : ∀ a, 0 < a → a < n → (1-ε)*D.sigma a * D.sigma (n-a) ≤ D.provisional n)
    (hf : D.Suffix (n-j)) (hp : 0 < D.provisional n) (hd : 0 < D.removed n) :
    (D.terminalLaw n).prob (fun z => D.surge i j J (D.observed D.test n) (List.ofFn z)) *
      D.removed n ≤ 4*D.provisional n / J := by
  have hq : ∑ v, D.observed D.test n v = 1 := by
    simp_rw [← D.observed_eq hp]
    exact Law.norm _
  have hu (v : V) : 0 ≤ D.observed D.test n v := by rw [← D.observed_eq hp]; exact Law.nonneg _ _
  have ht := D.surge_sum (U := D.reject) hj.le hn.le (hb _ (by omega)).1 hJ hu hq
    (fun x y z _ hy hz => (sub_le_self _ (weight_mem D.test_unit _).1).trans
      (D.pre_three x y z (by omega) (by omega))) hf
  refine le_trans (le_of_eq ?_) (ht.trans (div_le_div_of_nonneg_right
    (D.terminal_product hi hj hn.le hb he hs) hJ.le))
  simp only [Law.prob,Law.mean,D.terminal_density (by omega : 0 < n) hd,avg,
    exceptional,Finset.sum_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hd.ne',mul_assoc]

end LinearCycles.Intervals.Model
end
