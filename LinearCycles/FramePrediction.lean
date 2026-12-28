module

public import LinearCycles.AdaptedTests

/-! Compare a test after an arbitrary symmetry of the future with its original reference value. The outer test must be invariant under that symmetry. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Cuts
variable {L T i j : ℕ} {W F : ℕ → List A → ℝ} {S : Finset ℕ}
variable {s : Equiv.Perm A} {v : Equiv.Perm V} {a : ℕ}

omit [Fintype V] in
theorem past_mean (hp : 0 < D.referenceMass n k) (ha : a ≤ k) (hk : k ≤ n)
    (F g : List A → ℝ) :
    (D.referenceLaw hp).mean (fun z => F ((List.ofFn z).take k) *
      g (part (List.ofFn z) a k)) * D.referenceMass n k =
      avg D.law (k-a) (fun y => D.pastTest a F y * g y) * D.sigma (n-k) := by
  unfold part
  rw [D.prefix_mean hp hk (fun x => F x * g (x.drop a)),D.prefix_reverse ha]
  refine congrArg (· * D.sigma (n-k)) (avg_congr _ ?_)
  intro y _
  rw [pastTest,← avg_scale_right]
  refine avg_congr _ fun x hx => ?_
  simp only [← hx,List.drop_left,mul_assoc]

def rotated (k : ℕ) (s : Equiv.Perm A) (W F : ℕ → List A → ℝ) (i : ℕ) (z : Fin n → A) :=
  W i ((List.ofFn z).take k) * D.prediction (i+1) (F i) (turn s (part (List.ofFn z) (i+1) k))

omit [Fintype V] in
theorem rotated_bound (hs : D.Preserves v s) (ha : 0 < a) {F : List A → ℝ}
    (hF : ∀ x, 0 ≤ F x) {y : List A} (hy : 0 < y.length) :
    D.pastTest a (fun x => D.prediction a F (turn s (x.drop a))) y ≤
      D.pastTest a F (turn s y) := by
  have he : D.pastTest a (fun x => D.prediction a F (turn s (x.drop a))) y =
      avg D.law a (fun x => strict D.test (x++y)) * D.prediction a F (turn s y) := by
    rw [← avg_scale_right]
    apply avg_congr
    intro x hx
    have ht : (x++y).drop a = y := by rw [← hx,List.drop_left]
    simp only [ht]
  rw [he]
  have hh := D.past_bound ha (by intro; exact le_rfl : ∀ _ : List A, (1:ℝ) ≤ 1) hy
  simp only [pastTest,mul_one] at hh
  refine le_trans (mul_le_mul_of_nonneg_right hh (D.prediction_nonneg _ hF _)) ?_
  rw [← turn_weight s hs.test (x := y),prediction]
  by_cases hz : D.sigma a * weight D.test (turn s y) = 0
  · rw [hz,zero_mul]
    exact D.past_nonneg a hF _
  exact (mul_div_cancel₀ _ hz).le

omit [Fintype V] in
theorem rotated_test (hp : 0 < D.referenceMass n k) (hi : i+1 < k) (hk : k ≤ n)
    (hs : D.Preserves v s) (hF : ∀ x, 0 ≤ F i x) (f : (Fin n → A) → ℝ)
    (g : List A → ℝ) (hg : ∀ y, 0 ≤ g y)
    (he : ∀ z : Fin n → A, W i ((List.ofFn z).take k)*f z = g (part (List.ofFn z) (i+1) k))
    (ht : ∀ y : List A, y.length = k-(i+1) → g (turn s y) = g y) :
    (D.referenceLaw hp).mean (fun z => D.rotated k s W F i z * f z) ≤
      (D.referenceLaw hp).mean (fun z => recorded k W F i z * f z) := by
  let P (x : List A) := D.prediction (i+1) (F i) (turn s (x.drop (i+1)))
  have hh : avg D.law (k-(i+1)) (fun y => D.pastTest (i+1) P y * g y) ≤
      avg D.law (k-(i+1)) (fun y => D.pastTest (i+1) (F i) y * g y) := by
    rw [← turn_avg s D.law hs.raw _ (fun y => D.pastTest (i+1) (F i) y * g y)]
    apply avg_mono
    intro y hy
    rw [ht y hy]
    exact mul_le_mul_of_nonneg_right (D.rotated_bound hs (Nat.succ_pos _) hF (by omega)) (hg _)
  have hl := mul_le_mul_of_nonneg_right hh (show 0 ≤ D.sigma (n-k) from total_nonneg _ D.test_unit _)
  rw [← D.past_mean hp hi.le hk P g,← D.past_mean hp hi.le hk (F i) g] at hl
  refine le_trans (le_of_eq (Law.congr _ ?_)) ((le_of_mul_le_mul_right hl hp).trans_eq (Law.congr _ ?_))
  all_goals
    intro z _
    rw [← he]
    simp only [P,rotated,recorded,part]
    ring

end LinearCycles.Intervals.Model
end
