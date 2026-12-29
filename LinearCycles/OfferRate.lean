module

public import LinearCycles.OrderScale

/-! Normalize the two expected incidences to the probability of one offered cell. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Law Allocation Real Guards Sites Tests
open scoped Classical

variable {I T V : Type} [Fintype I] [Fintype T] [Fintype V]
  {N D₂ n : ℕ}

namespace OrderScale
variable (a : OrderScale N D₂ n) {r : ℝ} (hr : 1 ≤ r)
  (he : r⁻¹ * degreeScale N = offerSize N)

include a
theorem floor_pos : 0 < offerFloor N D₂ := by
  have := a.reserve.pos
  unfold offerFloor cutoff
  positivity

theorem contact_pos : 0 < contactCut N := by
  have := a.reserve.pos
  unfold contactCut
  positivity

theorem order_pos : 0 < orderCap N := by
  have := a.reserve.pos
  unfold orderCap
  positivity

include he in
theorem mean : r⁻¹ * (10^10 * columnCap N) ≤ siteLimit N := by
  rw [columnCap,mul_left_comm,← mul_assoc r⁻¹,he,← mul_assoc]
  exact a.reserve.second

include hr he in
theorem pair_risk :
    2*(r⁻¹*(r⁻¹*(2*(10^20 * partnerCap N)/contactCut N))) ≤ r⁻¹/10^7 := by
  have hp := a.pairs
  rw [← he] at hp
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ a.contact_pos (by norm_num),
    partnerCap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (by linarith : 0 ≤ r)))
  exact le_of_eq (by ring)

include hr in
theorem product_risk :
    2/(offerFloor N D₂*(orderCap N/2)^n) *
      (((n:ℝ)+1)*(r⁻¹*(10^10*(2*degreeScale N)) * siteLimit N^n)) ≤ r⁻¹/10^7 := by
  have hf := a.floor_pos
  have ho := a.order_pos
  rw [div_pow,← mul_div_assoc,div_div_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity)
    (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a.incidence (inv_nonneg.mpr (by linarith : 0 ≤ r)))
  exact le_of_eq (by ring)
end OrderScale

end LinearCycles.Sampling
end
