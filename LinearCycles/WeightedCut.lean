module

public import LinearCycles.BlockTest

/-! The exact reweighted trajectory law for a fixed cut index and
finite sums of its normalization factors. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

variable {A : Type} [Fintype A] (P : Law A) (Y : A → ℕ → ℝ)
  {n u k : ℕ}

def wbar (L : ℕ) (d : ℝ) (i : ℕ) := P.mean (W Y L d i)

theorem wbar_pos (L : ℕ) (d : ℝ) (i : ℕ) : 0 < wbar P Y L d i := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero (P.norm.trans_ne (by norm_num))
  exact (mul_pos (lt_of_le_of_ne (P.nonneg x) (Ne.symm hx))
    (weight_pos (Y x) L d i)).trans_le (single_le_sum
      (f := fun x => P.mass x * W Y L d i x)
      (fun x _ => mul_nonneg (P.nonneg _) (weight_pos _ _ _ _).le) (mem_univ x))

theorem wbar_le (hd : 0 < d) (L i : ℕ) : wbar P Y L d i ≤ 1 :=
  (P.mono (g := fun _ => 1) (fun _ => weight_le _ _ _ hd)).trans_eq (P.mean_const 1)

theorem wbar_sum (L : ℕ) (d : ℝ) : ∑ i ∈ range (L+1), wbar P Y L d i = Z P Y L d :=
  (P.sum _ (fun x i => W Y L d i x)).symm

theorem wbar_mono (L : ℕ) (d : ℝ) (h : n ≤ L+1) :
    (∑ i ∈ range n, wbar P Y L d i) ≤ Z P Y L d := by
  rw [← wbar_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => (wbar_pos _ _ _ _ _).le)

def weighted (L : ℕ) (d : ℝ) (i : ℕ) : Law A where
  mass x := P.mass x * W Y L d i x / wbar P Y L d i
  nonneg x := div_nonneg (mul_nonneg (P.nonneg x) (weight_pos _ _ _ _).le)
    (wbar_pos _ _ _ _ _).le
  norm := by rw [← sum_div]; exact div_self (wbar_pos P Y L d i).ne'

theorem weighted_mean (L : ℕ) (d : ℝ) (i : ℕ) (f : A → ℝ) :
    wbar P Y L d i * (weighted P Y L d i).mean f =
      P.mean (fun x => W Y L d i x * f x) := by
  have he := (wbar_pos P Y L d i).ne'
  rw [Law.mean,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [weighted,div_mul_eq_mul_div,mul_div_cancel₀ _ he,mul_assoc]

theorem log_weights (h : n ≤ L+1) (hd : 0 < d) :
    (∑ i ∈ range n, wbar P Y L d i * log (1 / wbar P Y L d i)) ≤
      Z P Y L d * (1 + log ((L+1:ℝ) / Z P Y L d)) := by
  have he : Z P Y L d ≤ (L:ℝ)+1 := by
    rw [← wbar_sum]
    exact (sum_le_sum fun i _ => wbar_le P Y hd L i).trans_eq (by simp)
  have hz := Z_pos P Y L d
  have hn : 0 ≤ log ((L+1:ℝ) / Z P Y L d) :=
    log_nonneg ((le_div_iff₀ hz).mpr (by simpa using he))
  let B := Z P Y L d / ((L:ℝ)+1)
  have hb : 0 < B := by unfold B; positivity
  calc
    _ ≤ ∑ i ∈ range n, (B + wbar P Y L d i * log ((L+1:ℝ)/Z P Y L d)) := by
      refine sum_le_sum fun i _ => ?_
      have hw := wbar_pos P Y L d i
      have hv := log_le_sub_one_of_pos (div_pos hb hw)
      rw [log_div hb.ne' hw.ne'] at hv
      have hh := mul_le_mul_of_nonneg_left hv hw.le
      rw [mul_sub,mul_sub,mul_div_cancel₀ _ hw.ne',mul_one] at hh
      have he : ((L:ℝ)+1)/Z P Y L d = B⁻¹ := by simp [B]
      rw [he,log_inv,one_div,log_inv]
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul,mul_add,mul_one]
      apply add_le_add
      · have hh : (n:ℝ) ≤ L+1 := by exact_mod_cast h
        exact (mul_le_mul_of_nonneg_right hh hb.le).trans_eq (mul_div_cancel₀ _ (by positivity))
      exact mul_le_mul_of_nonneg_right (wbar_mono P Y L d h) hn

end LinearCycles.Cuts
end
