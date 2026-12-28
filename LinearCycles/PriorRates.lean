module

public import LinearCycles.PowerSmoothing
public import LinearCycles.PastTransfer

/-! The number of short blocks, the weight discarded away from the minimum and the density cost are simultaneously small compared with the cut mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}
open Cuts

theorem log_controls (hr : 1 ≤ R) (ht : 10^24 ≤ (t:ℝ))
    (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24) :
    log (8*(R:ℝ)^C) ≤ t ∧ log R ≤ t := by
  have hn : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hp : 0 < (R:ℝ) := by linarith
  rw [ratioLimit,log_pow] at hl
  push_cast at hl
  rw [log_mul (by norm_num) (by positivity),log_pow]
  have hh := log_nonneg hn
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) C) hh]

theorem price_exp (hr : 1 ≤ R) (ht : 10^24 ≤ (t:ℝ)) (hs : t^100+1 ≤ R)
    (hl : log R ≤ t) :
    (((powers t).left:ℝ)+1)*exp (-((t:ℝ)^6/(powers t).depth)) ≤ 1 := by
  have hn : 1 ≤ (t:ℝ) := by linarith
  have hp : 0 < (t:ℝ) := by linarith
  have hh : (t:ℝ)^6/(powers t).depth = (t:ℝ)^2 := by
    rw [depth_eq hn]
    field_simp
  rw [hh,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  have hv : ((powers t).left:ℝ)+1 ≤ R := by
    change ((t^100:ℕ):ℝ)+1 ≤ R
    exact_mod_cast hs
  exact hv.trans ((log_le_iff_le_exp (by positivity : 0 < (R:ℝ))).mp
    (hl.trans (le_self_pow₀ hn (by decide))))

theorem prior_small (ht : 10^24 ≤ (t:ℝ)) (hs : (powers t).short R)
    (hl : log (ratioLimit R C) ≤ (t:ℝ)/10^24) :
    priceOfPrior (powers t).left (t^25) (t^50) ((t:ℝ)^6) (powers t).depth (8*(R:ℝ)^C)
      ≤ (t:ℝ)^77 := by
  have hs' : t^100+1 ≤ R := by change 2*(t^100+t^30+2) ≤ R at hs; omega
  have hr : 1 ≤ R := by omega
  have h₁ : 1 ≤ (t:ℝ) := by linarith
  have hn : 1 ≤ t := by exact_mod_cast h₁
  have he : (powers t).left / t^50 = t^50 := by
    change t^100/t^50=t^50
    rw [show 100=50+50 by decide,pow_add,Nat.mul_div_cancel _ (by positivity)]
  obtain ⟨hlog,hR⟩ := log_controls hr ht hl
  have hex := price_exp hr ht hs' hR
  have h₂ : (t:ℝ)^75 ≤ (t:ℝ)^77/100 := by
    have hv : 100 ≤ (t:ℝ)^2 := by linarith [le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0)]
    linarith [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (t:ℝ)^75)]
  rw [priceOfPrior,he]
  push_cast at *
  linarith [pow_le_pow_right₀ h₁ (by decide : 25 ≤ 75),
    pow_le_pow_right₀ h₁ (by decide : 51 ≤ 75),one_le_pow₀ (n := 75) h₁,
    mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (t:ℝ)^50)]

end LinearCycles.Pieces
end
