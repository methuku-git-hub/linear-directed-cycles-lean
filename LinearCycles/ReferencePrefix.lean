module

public import LinearCycles.ReferenceLaw

/-! An arbitrary nonnegative test of the retained future can be left in place when comparing two tests of the prefix. The suffix past the final cut integrates out. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

variable {a : ℕ} {F G : List A → ℝ}

omit [Fintype V] in
theorem prefix_mean (hp : 0 < D.referenceMass n k) (hk : k ≤ n) (F : List A → ℝ) :
    (D.referenceLaw hp).mean (fun z => F ((List.ofFn z).take k)) * D.referenceMass n k =
      avg D.law k ((fun x => strict D.test x * F x)) * D.sigma (n-k) := by
  rw [D.reference_mean hp (fun x => F (x.take k)),sigma,total,← avg_pair _ _ _ hk]
  apply avg_congr
  intro x _
  simp only [referenceWeight,part,List.drop_zero]
  ring

omit [Fintype V] in
theorem prefix_reverse (hk : a ≤ k) (F : List A → ℝ) :
    avg D.law k F = avg D.law (k-a) fun y => avg D.law a fun x => F (x++y) := by
  conv_lhs => rw [← Nat.add_sub_of_le hk,avg_append]
  unfold avg Law.mean
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype V] in
theorem prefix_compare (hp : 0 < D.referenceMass n k) (ha : a ≤ k) (hk : k ≤ n)
    (h : ∀ y : List A, y.length = k-a →
      avg D.law a (fun x => strict D.test (x++y) * F (x++y)) ≤
      avg D.law a (fun x => strict D.test (x++y) * G (x++y)))
    (f : List A → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (D.referenceLaw hp).mean (fun z => F ((List.ofFn z).take k) *
      f (part (List.ofFn z) a k)) ≤
    (D.referenceLaw hp).mean (fun z => G ((List.ofFn z).take k) *
      f (part (List.ofFn z) a k)) := by
  apply le_of_mul_le_mul_right _ hp
  unfold part
  rw [D.prefix_mean hp hk (fun x => F x * f (x.drop a)),
    D.prefix_mean hp hk (fun x => G x * f (x.drop a))]
  apply mul_le_mul_of_nonneg_right _ (total_nonneg _ D.test_unit _)
  rw [D.prefix_reverse ha,D.prefix_reverse ha]
  apply avg_mono
  intro y hy
  have hh := mul_le_mul_of_nonneg_right (h y hy) (hf y)
  rw [← avg_scale_right,← avg_scale_right] at hh
  refine le_trans (le_of_eq (avg_congr _ ?_)) (hh.trans_eq (avg_congr _ ?_))
  all_goals
    intro x hx
    simp only [← hx,List.drop_left,mul_assoc]

end LinearCycles.Intervals.Model
end
