module

public import LinearCycles.OfferLedger

/-! A positive contact costs at least the square of the minimum part charge, even after clipping. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Allocation Tests Tour Real
variable {N : ℕ} {A₀ : Finset (Arc V)} {j : Arc V}
  {q t : Turn V} {Y : Turn V → V → ℝ} {D : ℝ}
open Sites

theorem floor_compare {D₂ : ℕ} (hn : 1 ≤ (N:ℝ)) (hd : 1 ≤ D₂) :
    offerFloor N D₂ ≤ cutoff N D₂ ∧ cutoff N D₂ ≤ contactCut N := by
  have hp : 0 < (N:ℝ) := by linarith
  refine ⟨mul_le_of_le_one_right (by unfold cutoff; positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hn)),?_⟩
  rw [cutoff,← rpow_natCast,← rpow_neg hp.le,contactCut]
  have h : (1:ℝ) ≤ D₂ := by exact_mod_cast hd
  exact rpow_le_rpow_of_exponent_le hn (by linarith)

theorem paired_floor {D₂ : ℕ} (hn : 1 ≤ (N:ℝ)) (hd : 1 ≤ D₂) (hy : ∀ i v, 0 ≤ Y i v)
    (hf : ∀ i v, Y i v ≠ 0 → cutoff N D₂ ≤ Y i v) (hq : clipped N Y q t ≠ 0) :
    offerFloor N D₂ ≤ clipped N Y q t := by
  obtain ⟨h₁,h₂⟩ := floor_compare hn hd
  refine le_min ?_ (h₁.trans h₂)
  have hp : 0 < pairCharge ends Y q t :=
    (lt_of_le_of_ne (clipped_nn hy q t) (Ne.symm hq)).trans_le (min_le_left _ _)
  unfold pairCharge at hp ⊢
  split at hp
  next h =>
    rw [ite_eq_left h]
    obtain ⟨v,hv,he⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    obtain ⟨hu,hw⟩ := mul_ne_zero_iff.mp he
    refine le_trans (mul_le_mul (hf q v hu) (hf t v hw)
      (by unfold cutoff; positivity) (hy q v)) ?_
    exact single_le_sum (fun u _ => mul_nonneg (hy q u) (hy t u)) hv
  exact False.elim ((lt_irrefl _) hp)

theorem partner_column (hn : 1 ≤ (N:ℝ)) :
    partnerCap N ≤ columnCap N ∧ columnCap N ≤ degreeScale N ∧ turnCap N ≤ degreeScale N := by
  have h₁ : partnerRate N ≤ residualCap N := rpow_le_rpow_of_exponent_le hn (by norm_num)
  have h₂ : residualCap N ≤ 1 := by
    unfold residualCap
    exact rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hd : 0 ≤ degreeScale N := by unfold degreeScale; positivity
  refine ⟨mul_le_mul_of_nonneg_left h₁ hd,mul_le_of_le_one_right hd h₂,?_⟩
  rw [degreeScale,← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hn (by norm_num)

end LinearCycles.Sampling
end
