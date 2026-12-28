module

public import LinearCycles.CrossingCount

/-! A finite splitting induction. The inner charge keeps all shorter tests
on the charged interval. Isolating both sides costs at most a factor four. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} [Fintype A] (P : Law A) {a b k n : ℕ} {f : List A → ℝ} {r : ℕ → ℝ} {ε : ℝ}

variable (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hr : ∀ l, 0 ≤ r l)
include hf he' hr

theorem crossing_debt (hp : ∀ l ≤ n, Paid P f r l) (hj : ∀ m < n, Joined P f ε m)
    {i : Index} (hi : i ∈ crossing 0 k n) :
    total P f i.1 * cost P f (rank i) * total P f (n-i.2) ≤
      r (rank i) * (4 * total P f k * total P f (n-k)) := by
  have hh := mem_crossing.mp hi
  have ht := total_nonneg P hf
  have hu := hp (rank i) (by unfold rank; omega) (k-i.1) (by omega) (by unfold rank; omega)
  rw [show rank i - (k-i.1) = i.2 - k by unfold rank; omega] at hu
  have ha := isolate P hf he' (hj k (by omega)) (by omega : i.1 ≤ k)
  have hb := isolate P hf he' (hj (n-k) (by omega)) (by omega : i.2-k ≤ n-k)
  rw [show n-k-(i.2-k) = n-i.2 by omega] at hb
  calc
    _ ≤ total P f i.1 * (r (rank i) * total P f (k-i.1) * total P f (i.2-k)) *
        total P f (n-i.2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu (ht _)) (ht _)
    _ = r (rank i) * ((total P f i.1 * total P f (k-i.1)) *
        (total P f (i.2-k) * total P f (n-i.2))) := by ring
    _ ≤ r (rank i) * ((2*total P f k) * (2*total P f (n-k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ha hb (mul_nonneg (ht _) (ht _))
        (mul_nonneg (by norm_num) (ht _))) (hr _)
    _ = _ := by ring

theorem join_step (hp : ∀ l ≤ n, Paid P f r l) (hj : ∀ m < n, Joined P f ε m)
    (hb : 4 * ∑ l ∈ Icc 2 n, l * r l ≤ ε) : Joined P f ε n := by
  intro k hk
  let D := total P f k * total P f (n-k)
  have hd : 0 ≤ D := mul_nonneg (total_nonneg P hf _) (total_nonneg P hf _)
  have hv : D - total P f n ≤ ε * D := by
    refine (total_defect P hf hk).trans ?_
    refine (sum_le_sum fun i hi => crossing_debt P hf he' hr hp hj hi).trans ?_
    rw [← Finset.sum_mul]
    have hu := (mul_le_mul_of_nonneg_left (count r hr k n) (by norm_num : (0:ℝ) ≤ 4)).trans hb
    exact le_trans (le_of_eq (by unfold D; ring)) (mul_le_mul_of_nonneg_right hu hd)
  unfold D at hv
  linarith

theorem split_induction (hp : ∀ l ≤ n, Paid P f r l)
    (hb : 4 * ∑ l ∈ Icc 2 n, l * r l ≤ ε) :
    ∀ m ≤ n, Joined P f ε m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    apply join_step P hf he' hr (fun l hl => hp l (hl.trans hm))
      (fun k hk => ih k hk (hk.le.trans hm))
    exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right hm) (fun l _ _ => mul_nonneg (by positivity) (hr l)))
      (by norm_num : (0:ℝ) ≤ 4)).trans hb

end LinearCycles.Intervals
end
