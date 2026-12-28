module

public import LinearCycles.CutLaw
public import LinearCycles.BlockTest

/-! Control a nonnegative test at the tilted cut by a block of forward translates. The entire trajectory may be recorded by the test. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

variable {A : Type} [Fintype A] (P : Law A) (Y : A → ℕ → ℝ)
  {g : A → ℕ → ℝ} {n k : ℕ}

theorem slide_one (hd : 0 < d) (hg : ∀ x i, 0 ≤ g x i ∧ g x i ≤ 1)
    (hn : n ≤ L+1) (hp : 0 < n) (hk : k ≤ n) :
    let Q := joint P Y L d
    let z := Z P Y L d
    z * Q.mean (fun r => g r.2 r.1.val) ≤
      z * Q.mean (fun r => g r.2 (r.1.val+k)) + n * (3 + P.mean (expense Y L d)) := by
  have hv := eval_change P Y g hd (fun x i => by rw [abs_of_nonneg (hg x i).1]; exact (hg x i).2)
    (Nat.sub_add_cancel hn) hk hp
  have hu : evalTest P Y g L d (L+1-n) k ≤ evalTest P Y g L d (L+1) k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      (fun i _ _ => P.ge_zero fun x => mul_nonneg (weight_pos _ _ _ _).le (hg _ _).1)
  dsimp only
  rw [joint_mean P Y _ _ (fun i x => g x i),joint_mean P Y _ _ (fun i x => g x (i+k))]
  change evalTest P Y g L d (L+1) 0 ≤ evalTest P Y g L d (L+1) k + _
  linarith only [(abs_le.mp hv).1,hu]

theorem slide_block (hd : 0 < d) (hg : ∀ x i, 0 ≤ g x i ∧ g x i ≤ 1)
    (hn : n ≤ L+1) (hp : 0 < n)
    (hz : (n:ℝ)^2 * (3 + P.mean (expense Y L d)) ≤ Z P Y L d) :
    let Q := joint P Y L d
    n * Q.mean (fun r => g r.2 r.1.val) ≤
      Q.mean (fun r => ∑ k ∈ range n, g r.2 (r.1.val+k)) + 1 := by
  have hh := sum_le_sum (s := range n) fun k hk =>
    slide_one P Y hd hg hn hp (mem_range.mp hk).le
  dsimp only at hh ⊢
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← Finset.mul_sum,← Law.sum] at hh
  apply le_of_mul_le_mul_left _ (Z_pos P Y L d)
  linarith only [hh,hz]

end LinearCycles.Cuts
end
