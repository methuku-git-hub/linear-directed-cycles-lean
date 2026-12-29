module

public import LinearCycles.ReturnMeasure

/-! A charge conditioned on either endpoint can be extended past the next independent walk without increasing its uniform bound. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}
variable {Y : Type} {M δ : ℝ}
namespace Returns

variable (P : Paths X K A) (Q : Paths X L B) {f : A → ℝ} {g : B → ℝ}
  {a b : ℝ} (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)

theorem sum_left {u v : V → ℝ} (ha : 0 ≤ a) (hu : ∀ i, u i ≤ a) (hv : ∀ i, 0 ≤ v i)
    (hb : ∑ i, v i ≤ b) : ∑ i, u i * v i ≤ a*b := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hu i) (hv i)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hb ha

theorem sum_right {u v : V → ℝ} (hb : 0 ≤ b) (hv : ∀ i, v i ≤ b) (hu : ∀ i, 0 ≤ u i)
    (ha : ∑ i, u i ≤ a) : ∑ i, u i * v i ≤ a*b := by
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hu i)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ha hb

theorem add_entry (ha : 0 ≤ a) (hi : ∀ u v, P.measure f u v ≤ a)
    (hj : ∀ u v, Q.measure g u v ≤ a) (u v : V) :
    (P.join Q).measure (Paths.added f g) u v ≤ a+a := by
  rw [Paths.join_measure]
  exact add_le_add ((sum_left ha (hi u) (fun i => Q.total_nn i v) (Q.right v)).trans_eq (mul_one _))
    ((sum_right ha (fun i => hj i v) (P.total_nn u) (P.left u)).trans_eq (one_mul _))

include hf in
theorem add_row (ha : 0 ≤ a) (hi : ∀ u, row (P.measure f) u ≤ a)
    (hj : ∀ u, row (Q.measure g) u ≤ a) (u : V) :
    row ((P.join Q).measure (Paths.added f g)) u ≤ a+a := by
  simp only [row,Paths.join_measure,conv,sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [sum_comm]
    simp only [← Finset.mul_sum]
    exact (sum_right zero_le_one Q.left (P.measure_nn hf u) (hi u)).trans_eq (mul_one _)
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  exact (sum_right ha hj (P.total_nn u) (P.left u)).trans_eq (one_mul _)

include hg in
theorem add_col (ha : 0 ≤ a) (hi : ∀ v, col (P.measure f) v ≤ a)
    (hj : ∀ v, col (Q.measure g) v ≤ a) (v : V) :
    col ((P.join Q).measure (Paths.added f g)) v ≤ a+a := by
  simp only [col,Paths.join_measure,conv,sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [sum_comm]
    simp only [← Finset.sum_mul]
    exact (sum_left ha hi (fun i => Q.total_nn i v) (Q.right v)).trans_eq (mul_one _)
  rw [sum_comm]
  simp only [← Finset.sum_mul]
  exact (sum_left zero_le_one P.right (fun i => Q.measure_nn hg i v) (hj v)).trans_eq (one_mul _)

end Returns
end LinearCycles.Sampling
end
