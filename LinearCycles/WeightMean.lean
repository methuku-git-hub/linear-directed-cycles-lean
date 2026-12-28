module

public import LinearCycles.Shift

/-! Integrate the variation and lower bounds over the terminal law,
including a bad set of trajectories of explicitly bounded mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

variable {A : Type} [Fintype A] (P : Law A) (Y : A → ℕ → ℝ)

def Z (L : ℕ) (d : ℝ) := P.mean fun x => mass (Y x) L d

def good (L : ℕ) (R b : ℝ) (x : A) :=
  Mild (Y x) L R ∧ b ≤ Y x L - Y x 0

def expense (L : ℕ) (d : ℝ) (x : A) := movement (weight (Y x) L d) L

theorem Z_pos (L : ℕ) (d : ℝ) : 0 < Z P Y L d := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero
    (P.norm.trans_ne (by norm_num))
  have hp := lt_of_le_of_ne (P.nonneg x) (Ne.symm hx)
  exact (mul_pos hp (mass_pos (Y x) L d)).trans_le (single_le_sum (f :=
    fun x => P.mass x * mass (Y x) L d)
    (fun x _ => mul_nonneg (P.nonneg _) (mass_pos _ _ _).le) (mem_univ x))

theorem Z_lb (hR : 0 ≤ R) (L : ℕ) (d b : ℝ) :
    b * P.prob (good Y L R b) ≤ R * Z P Y L d := by
  rw [Z,Law.prob,← P.scale,← P.scale]
  apply Law.mono
  intro x
  split
  next h => rw [mul_one]; exact h.2.trans (mass_lb h.1 hR _)
  rw [mul_zero]
  exact mul_nonneg hR (mass_pos _ _ _).le

omit [Fintype A] in
theorem expense_le (hd : 0 < d) (L : ℕ) (x : A) : expense Y L d x ≤ L := by
  have hh (i j : ℕ) : weight (Y x) L d i - weight (Y x) L d j ≤ 1 :=
    (sub_le_self _ (weight_pos _ _ _ _).le).trans (weight_le _ _ _ hd)
  have he (i : ℕ) : |weight (Y x) L d (i+1) - weight (Y x) L d i| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [hh i (i+1)],hh _ _⟩
  exact (sum_le_sum (s := range L) fun i _ => he i).trans_eq (by simp)

theorem expense_mean (hd : 0 < d) (hR : 0 ≤ R) (L : ℕ) (b : ℝ) :
    d * P.mean (expense Y L d) ≤ d + 2*R*Z P Y L d +
      (d*L) * P.prob (fun x => ¬good Y L R b x) := by
  rw [Z,Law.prob,← P.scale,← P.scale,← P.scale]
  conv_rhs => lhs; lhs; rw [← P.mean_const d]
  rw [← P.plus,← P.plus]
  apply P.mono
  intro x
  split
  · rw [mul_one]
    have hm := mass_pos (Y x) L d
    have he := mul_le_mul_of_nonneg_left (expense_le Y hd L x) hd.le
    exact he.trans (le_add_of_nonneg_left (by positivity))
  next h =>
    rw [mul_zero,add_zero]
    exact movement_bound (not_not.mp h).1 hR hd

end LinearCycles.Cuts
end
