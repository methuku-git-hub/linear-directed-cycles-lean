module

public import LinearCycles.CutVariation

/-! A bounded test of the shifted positions changes little under
weights of small variation. Dropping the last block is charged separately. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

variable {a : ℕ → ℝ} {n k : ℕ}

theorem sum_difference (a : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ range n, (a (i+k)-a i)) = ∑ i ∈ range k, (a (i+n)-a i) := by
  rw [sum_sub_distrib,sum_sub_distrib]
  have h := congrArg (fun m => ∑ i ∈ range m, a i) (add_comm k n)
  rw [sum_range_add,sum_range_add,show (fun i => a (k+i)) = fun i => a (i+k)
    from funext fun i => congrArg a (add_comm k i),show (fun i => a (n+i)) = fun i => a (i+n)
    from funext fun i => congrArg a (add_comm n i)] at h
  linarith

theorem sum_shift_up (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (n k : ℕ) :
    (∑ i ∈ range n, (a (i+k)-a i)) ≤ k := by
  rw [sum_difference]
  exact (sum_le_sum (fun i _ => (sub_le_self _ (ha i).1).trans (ha (i+n)).2)).trans_eq
    (by simp)

set_option maxHeartbeats 600000 in
theorem sum_tilt (F : ℕ → ℝ) (c : ℝ) (hd : 0 < d) (h : n+k ≤ L+1) :
    let w := weight (tilt F c) L d
    (∑ i ∈ range n, w i * (F i-F (i+k))) ≤
      d*k + (c*k) * (∑ i ∈ range n, w i) := by
  have he := sum_le_sum (s := range n) fun i hi =>
    tilt_shift (L := L) F c hd i k (by have := mem_range.mp hi; omega)
  dsimp only at he ⊢
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at he
  have hw := sum_shift_up (a := weight (tilt F c) L d)
    (fun i => ⟨(weight_pos _ _ _ _).le,weight_le _ _ _ hd⟩) n k
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left hw hd.le) le_rfl)

theorem move_one (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) (n : ℕ) :
    |(∑ i ∈ range n, a i*g (i+1)) - (∑ i ∈ range n, a i*g i)| ≤ 2 + movement a n := by
  have ht (i) : |a i*g i| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (ha i).1]
    exact (mul_le_of_le_one_right (ha i).1 (hg i)).trans (ha i).2
  have he : ((∑ i ∈ range n, a i*g (i+1)) - (∑ i ∈ range n, a i*g i)) =
      a n*g n - a 0*g 0 - ∑ i ∈ range n, (a (i+1)-a i)*g (i+1) := by
    rw [← sum_sub_distrib,← sum_range_sub (fun i => a i*g i) n,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · linarith [ht n,ht 0]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg _)

theorem move_many (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) (n k : ℕ) :
    |(∑ i ∈ range n, a i*g (i+k)) - (∑ i ∈ range n, a i*g i)| ≤ k * (2 + movement a n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := move_one ha (g := fun i => g (i+k)) (fun _ => hg _) n
    simp only [Nat.add_right_comm _ 1 k,← Nat.add_assoc] at he ⊢
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * _)]
    exact (abs_sub_le _ _ _).trans (add_le_add he ih)

end LinearCycles.Cuts
end
