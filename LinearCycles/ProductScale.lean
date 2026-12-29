module

public import LinearCycles.ReserveRates

/-! Choose the product length after the lower cutoff exponent. The extra factor from ordered tuples is absorbed at the common scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Real Filter Guards
variable {N r : ℕ} {γ γ₀ τ ξ : ℝ}
open Sites
variable {D₂ n : ℕ} {prob₀ : ℝ}

def minimumFee (N D₂ : ℕ) := cutoff N D₂ / degreeScale N

def tupleOrder (D₂ : ℕ) := 10*(D₂+100)

structure ProductScale (N D₂ n : ℕ) : Prop where
  positive : 0 < (N:ℝ)
  overlap : 4*(n:ℝ)*(10*watchCut N) ≤ residualCap N
  incidence : 40*10^7*((n:ℝ)+1)*2^n*(turnCap N*(rawCap N)^n) ≤
    minimumFee N D₂*(residualCap N)^n

theorem product_scale (D₂ : ℕ) : ∀ᶠ N in atTop, ProductScale N D₂ (tupleOrder D₂) := by
  let n := tupleOrder D₂
  have height : (13:ℝ)/1000 + (-98/100)*n < (-(D₂:ℝ)-100) + (-6/100)*n := by
    unfold n tupleOrder
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) D₂]
  filter_upwards [eventually_ge_atTop 1,scale_compare (40*(n:ℝ)) (by norm_num : (-8:ℝ)/100 < -6/100),
    scale_compare (40*10^7*((n:ℝ)+1)*2^n) height] with N hN h₁ h₂
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨hp,le_trans (le_of_eq ?_) h₁,?_⟩
  · change 4*(n:ℝ)*(10*watchCut N) = 40*n*watchCut N
    ring
  rw [rpow_add hp,rpow_add hp,rpow_mul_natCast (by positivity),rpow_mul_natCast (by positivity),
    rpow_sub hp,rpow_neg hp.le,rpow_natCast,show (100:ℝ) = ↑(100:ℕ) by norm_num,rpow_natCast] at h₂
  exact h₂

theorem ProductScale.inc (h : ProductScale N D₂ n) (hp : 0 ≤ prob₀) :
    2/(minimumFee N D₂*(residualCap N/2)^n) *
      (((n:ℝ)+1)*(prob₀*(20*turnCap N) * rawCap N^n)) ≤ prob₀/10^7 := by
  have hn := h.positive
  have ha : 0 < minimumFee N D₂ := by unfold minimumFee cutoff degreeScale; positivity
  have hr : 0 < residualCap N := by unfold residualCap; positivity
  rw [div_pow,← mul_div_assoc,div_div_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity)
    (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.incidence hp)
  exact le_of_eq (by ring)

end LinearCycles.Sampling
end
