module

public import LinearCycles.WeightMean

/-! Uniform estimates on signed endpoint tests, including the last
cuts that are absent after a shift. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

theorem movement_pos (a : ℕ → ℝ) (n : ℕ) : 0 ≤ movement a n :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem movement_mono (a : ℕ → ℝ) {n m : ℕ} (h : n ≤ m) :
    movement a n ≤ movement a m :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => abs_nonneg _)

theorem short_test {a g : ℕ → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ i, |g i| ≤ 1) {n u k : ℕ} (hu : n+u = L+1) (hk : k ≤ u) (hp : 0 < u) :
    |(∑ i ∈ range n, a i*g (i+k)) - (∑ i ∈ range (L+1), a i*g i)| ≤
      u * (3 + movement a L) := by
  have hv : |∑ i ∈ range u, a (n+i)*g (n+i)| ≤ (u:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _ ∈ range u, (1:ℝ)) ?_ (by simp))
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (ha _).1]
    exact (mul_le_of_le_one_right (ha _).1 (hg _)).trans (ha _).2
  have he := move_many ha hg n k
  have hm := movement_mono a (show n ≤ L by omega)
  have hh : (k:ℝ) * (2 + movement a n) ≤ (u:ℝ) * (2 + movement a L) := by
    have := movement_pos a n
    gcongr
  rw [← hu,sum_range_add]
  exact (abs_sub_le _ (∑ i ∈ range n, a i*g i) _).trans
    ((add_le_add (he.trans hh) (by simpa using hv :
      |(∑ i ∈ range n, a i*g i) - ((∑ i ∈ range n, a i*g i) +
        ∑ i ∈ range u, a (n+i)*g (n+i))| ≤ (u:ℝ))).trans_eq (by ring))

variable {A : Type} [Fintype A] (P : Law A) (Y g : A → ℕ → ℝ)
  {n u k : ℕ}

def W (Y : A → ℕ → ℝ) (L : ℕ) (d : ℝ) (i : ℕ) (x : A) := weight (Y x) L d i

def evalTest (L : ℕ) (d : ℝ) (n k : ℕ) :=
  ∑ i ∈ range n, P.mean fun x => W Y L d i x * g x (i+k)

theorem eval_change (hd : 0 < d) (hg : ∀ x i, |g x i| ≤ 1)
    (hu : n+u = L+1) (hk : k ≤ u) (hp : 0 < u) :
    |evalTest P Y g L d n k - evalTest P Y g L d (L+1) 0| ≤
      u * (3 + P.mean (expense Y L d)) := by
  have he : ∀ x, |(∑ i ∈ range n, W Y L d i x*g x (i+k)) -
      (∑ i ∈ range (L+1), W Y L d i x * g x i)| ≤ (u:ℝ) * (3 + expense Y L d x) := by
    intro x
    exact short_test (a := weight (Y x) L d)
      (fun i => ⟨(weight_pos _ _ _ _).le,weight_le _ _ _ hd⟩) (hg x) hu hk hp
  have hl := P.mono (fun x => (abs_le.mp (he x)).1)
  have hr := P.mono (fun x => (abs_le.mp (he x)).2)
  have hneg (f : A → ℝ) : P.mean (fun x => - f x) = -P.mean f := by
    simp only [Law.mean,mul_neg,sum_neg_distrib]
  simp only [hneg,P.minus,P.sum,P.scale,P.plus,P.mean_const] at hl hr
  exact abs_le.mpr ⟨hl,hr⟩

end LinearCycles.Cuts
end
