module

public import LinearCycles.ReserveScale

/-! Uniform bounds for both reservation experiments at the chosen arc and offer rates. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Real Filter Guards
variable {N r : ℕ} {γ γ₀ τ ξ : ℝ}
namespace ReserveScale
variable (a : ReserveScale N)
include a

theorem high : (200:ℝ) ≤ N := by exact_mod_cast a.large
theorem one : 1 ≤ (N:ℝ) := by linarith only [a.high]
theorem pos : 0 < (N:ℝ) := by linarith only [a.high]

theorem card_le : 20*turnCap N ≤ (N:ℝ)*watchCut N := by
  refine a.card.trans (mul_le_mul_of_nonneg_right ?_ (by unfold watchCut; positivity))
  exact (rpow_le_rpow_of_exponent_le a.one (by norm_num : (1:ℝ)/10 ≤ 1)).trans_eq (rpow_one _)

theorem arc_site (hg : γ₀ ≤ 1) {b : ℝ} (hb : b ≤ turnCap N) (hp : 0 ≤ γ₀) :
    128*arcRate γ₀ N*b ≤ watchCut N*firstRate N := by
  have ha := div_le_div_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) N)
  refine le_trans ?_ a.first
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a.raw (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_assoc,← mul_assoc,show (2:ℝ)*64 = 128 by norm_num]
  exact (mul_le_mul_of_nonneg_left hb (by unfold arcRate; positivity : 0 ≤ 128*arcRate γ₀ N)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num))
      (by unfold turnCap; positivity))

theorem first_le : firstRate N ≤ siteLimit N := by
  rw [siteLimit,← rpow_neg (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le a.one (by norm_num)

theorem rare_arc {p w : ℝ} (hw : 2*(p*N)*w ≤ 1) : 2*p*w ≤ 1/10 := by
  apply le_of_mul_le_mul_right _ a.pos
  exact le_trans (le_of_eq (by ring : 2*p*w*N = 2*(p*N)*w))
    (hw.trans (by linarith only [a.high]))

theorem rare_offer (h : SamplingScale γ γ₀ τ ξ N) :
    (arcRate γ₀ N * massScale γ₀ N / offerSize N)⁻¹ ≤ 1/10 := by
  rw [h.degree,inv_div,degreeScale,div_le_iff₀ (by have := a.pos; positivity)]
  refine h.offers.2.trans ?_
  have hh : (N:ℝ)^2 ≤ (N:ℝ)^100 := pow_le_pow_right₀ a.one (by decide)
  nlinarith only [a.high,hh]

end ReserveScale

end LinearCycles.Sampling
end
