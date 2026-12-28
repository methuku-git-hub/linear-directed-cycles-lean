module

public import LinearCycles.WeightedCut

/-! The joint distribution of the terminal word and the initial cut.
Only positions carrying original mass enter the support. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

variable {A : Type} [Fintype A] (P : Law A) (Y : A → ℕ → ℝ)

def joint (L : ℕ) (d : ℝ) : Law (Fin (L+1) × A) where
  mass z := P.mass z.2 * W Y L d z.1.val z.2 / Z P Y L d
  nonneg z := div_nonneg (mul_nonneg (P.nonneg _) (weight_pos _ _ _ _).le)
    (Z_pos P Y L d).le
  norm := by
    rw [Fintype.sum_prod_type,show (∑ i : Fin (L+1), ∑ a,
      P.mass a * W Y L d i.val a / Z P Y L d) =
        ∑ i : Fin (L+1), wbar P Y L d i.val / Z P Y L d from
      sum_congr rfl fun _ _ => (sum_div _ _ _).symm,
      ← sum_div,Fin.sum_univ_eq_sum_range (wbar P Y L d),wbar_sum]
    exact div_self (Z_pos P Y L d).ne'

theorem joint_support {z : Fin (L+1) × A} (h : (joint P Y L d).mass z ≠ 0) :
    P.mass z.2 ≠ 0 :=
  left_ne_zero_of_mul (div_ne_zero_iff.mp h).1

theorem joint_mean (L : ℕ) (d : ℝ) (f : ℕ → A → ℝ) :
    Z P Y L d * (joint P Y L d).mean (fun z => f z.1.val z.2) =
      ∑ i ∈ range (L+1), P.mean fun z => W Y L d i z * f i z := by
  have hz := (Z_pos P Y L d).ne'
  rw [Law.mean,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
  simp only [Finset.mul_sum,joint,div_mul_eq_mul_div,mul_div_cancel₀ _ hz,mul_assoc,Law.mean]

theorem joint_upper (hd : 0 < d) (z : Fin (L+1) × A) :
    (joint P Y L d).mass z ≤ P.mass z.2 / Z P Y L d :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_right (P.nonneg _) (weight_le _ _ _ hd))
    (Z_pos _ _ _ _).le

end LinearCycles.Cuts
end
