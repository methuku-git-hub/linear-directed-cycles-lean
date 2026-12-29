module

public import LinearCycles.OfferLedger

/-! The product length is fixed after the lower cutoff exponent, before choosing the common scale. Both risk contributions tend to zero relative to the coin probability. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Law Allocation Real Guards Sites Tests
open scoped Classical

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V]
  {N D₂ n : ℕ}

def orderLength (D₂ : ℕ) := 101*(D₂+100)

structure OrderScale (N D₂ n : ℕ) : Prop where
  reserve : ReserveScale N
  overlap : 4*(n:ℝ)*(10^10*contactCut N) ≤ orderCap N
  pairs : 4*10^27*(offerSize N*partnerRate N) ≤ contactCut N
  incidence : 4*10^17*((n:ℝ)+1)*2^n*(degreeScale N*(siteLimit N)^n) ≤
    offerFloor N D₂*(orderCap N)^n

open Filter

theorem order_scale (D₂ : ℕ) : ∀ᶠ N in atTop, OrderScale N D₂ (orderLength D₂) := by
  let n := orderLength D₂
  have hh : 100 + (-(1:ℝ)/20)*n < (-(D₂:ℝ) + -(D₂:ℝ)) + (-3/1000)*n := by
    unfold n orderLength
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) D₂]
  filter_upwards [reserve_scale,scale_compare (4*(n:ℝ)*10^10)
    (by norm_num : -(35:ℝ)/10000 < -3/1000),
    scale_compare (4*10^27) (by norm_num : (1:ℝ)/1000 + -15/100 < -35/10000),
    scale_compare (4*10^17*((n:ℝ)+1)*2^n) hh] with N ha hb hc hd
  have hp := ha.pos
  refine ⟨ha,?_,?_,?_⟩
  · rw [← mul_assoc]
    exact hb
  · rw [rpow_add hp] at hc
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^((1:ℝ)/1000)))
        (by unfold partnerRate; positivity : 0 ≤ partnerRate N)) (by positivity)) hc
  rw [rpow_add hp,rpow_add hp,rpow_mul_natCast hp.le,rpow_mul_natCast hp.le,
    rpow_add hp,show (100:ℝ) = ↑(100:ℕ) by norm_num,rpow_natCast,rpow_neg hp.le,
    rpow_natCast,neg_div,rpow_neg hp.le] at hd
  exact hd

end LinearCycles.Sampling
end
