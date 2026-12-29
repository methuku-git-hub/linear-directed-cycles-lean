module

public import LinearCycles.TrialRisks

/-! The accepted total charge and the small end-contact charges from all proposals in a single round. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v : V} {N : ℕ}
variable {s t : State I V Ω}
variable {p : ℝ}
variable [Fintype V] {T : I → V → ℝ} {l : I} {a : Option (Ω l)} {δ : ℝ}
variable {η : ℝ} {F : ∀ i, Option (Ω i) → Prop}
    {x : ∀ i, Option (Ω i)} {C : Finset I}
variable {S : Finset I} (h : D.Trial s p) (ht : D.Pins T N) (hN : ChargeScale N)

omit [Fintype V] [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem tiny_bound (hs : D.Short N) (T : I → V → ℝ) (hp : 0 ≤ δ)
    (i l : I) (a : Option (Ω l)) : D.tinyPay T δ i l a ≤ (N:ℝ)^2*δ := by
  cases a
  · simp [tinyPay,bill,offered]; positivity
  next q =>
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs.length l q) hp)
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun v _ => ?_
    split
    next h' => exact h'.2.2.le
    exact hp

include ht hN

theorem Trial.tiny_risk (hs : D.Short N) (hc : D.Capped s T) (hu : p ≤ heavyCut N)
    (i : I) (hl : ∀ l, D.reaches i l → l ∈ S) :
    Reliable h.law S (exponent N) (within (D.tinyPay T (p^4) i) (p*fineRate N)) := by
  have hp := h.pos
  have := hN.pos
  refine (within_reliable h.law _ (S := S) ?_ (fun l a => ht.bill_nn i (D.low T (p^4) i) l a)
    (tiny_bound hs T (by positivity) i) (by positivity)
    (by unfold fineRate; positivity : 0 < p*fineRate N) ?_).weaken (Subset.refl _) (hN.fine_margin hp hu)
  · exact fun l _ _ h' => hl l (bill_reaches ht h')
  exact (h.end_mean ht hc i (D.low T (p^4) i) (fun _ _ h' => h'.2.1)).trans
    (by linarith only [mul_le_mul_of_nonneg_left hN.fine hp.le])

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem Survivors.budget (hc : D.Survivors T δ (heavyCut N) F x C)
    (hs : D.Short N) (i : I)
    (hh : within (D.light T δ (heavyCut N) i) (allowance N/2) x) :
    ∑ l ∈ C, D.charge T δ i l (x l) ≤ allowance N := by
  exact (hc.charges ht hs hN.cut i hh).trans (by linarith only [hN.margin])

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem Survivors.end_budget (hc : D.Survivors T δ (heavyCut N) F x C)
    (hs : D.Short N) (i : I)
    (hh : within (D.light T δ (heavyCut N) i) (allowance N/2) x) :
    ∑ l ∈ C, D.endPay T δ i l (x l) ≤
      min (∑ l, D.endPay T δ i l (x l)) (allowance N) := by
  refine le_min (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ =>
    ht.bill_nn _ _ _ _) (le_trans (sum_le_sum fun l _ => ?_) (hc.budget ht hN hs i hh))
  rw [charge_split]
  exact le_add_of_nonneg_right (ht.bill_nn _ _ _ _)

end Lists

end LinearCycles.ListChoice
end
