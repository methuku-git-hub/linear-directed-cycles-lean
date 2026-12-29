module

public import LinearCycles.RectRoom

/-! An explicit lower tail for rectangles. A margin of fifteen hundredths of the target degree absorbs the concentration error. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Sampling Allocation
variable {L M : Finset (Cell E)} {r K D Q : ℝ} (hr : 1 ≤ r)
  {b : Bool} {m₀ : E → Prop} {A B : Finset E}
  {z : ↥L → Bool} {q : Cell E}
variable [Fintype E] {V : Type} {src dst : E → V} {v : V}
variable (g : Board src dst m₀ L D)
variable (he : r⁻¹ * D = K) (hk : 0 < K)

omit [Fintype E] in
theorem rect_sample (L : Finset (Cell E)) (b : Bool) (A B : Finset E) (z : ↥L → Bool) :
    rect L b A B ∩ offers L z = rect (offers L z) b A B := by
  ext q
  simp only [mem_rect,mem_inter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨offers_sub h.1,h.2⟩,h.1⟩⟩

include g hr he in
theorem Board.expected_upper (b : Bool) (A B : Finset E) :
    r⁻¹ * (rect L b A B).card ≤ 3 * (K*A.card) := by
  have hp : 0 ≤ r⁻¹ := inv_nonneg.mpr (by linarith)
  have hh := mul_le_mul_of_nonneg_left (g.rect_upper b A B) hp
  rw [← he]
  linarith only [hh,show 0 ≤ r⁻¹ * (rect L b A B).card by positivity]

include g hr he hk in
theorem Board.underflow (hA : A.Nonempty) {a : ℝ}
    (hh : ∀ x ∈ A, (a+15/100)*D + D/1000 ≤ ((B ∩ fiber src dst (!b) (port src dst b x)).card:ℝ)) :
    (independent (bids L hr)).prob
      (fun z => ((rect (offers L z) b A B).card:ℝ) ≤ a*(K*A.card)) ≤
      2 * exp (-(K*A.card/10000)) := by
  have hp : 0 ≤ r⁻¹ := inv_nonneg.mpr (by linarith)
  have ht := mul_le_mul_of_nonneg_left (g.rect_lower hh) hp
  have ha := card_pos.mpr hA
  refine few_bids (M := rect L b A B) hr (filter_subset _ _) (by positivity) (g.expected_upper hr he b A B) ?_
  intro y hy
  rw [rect_sample]
  rw [← he] at hy ⊢
  linarith only [ht,hy]

end LinearCycles.Cascade
end
