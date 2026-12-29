module

public import LinearCycles.EndOscillation

/-! Sum the coordinate costs in both directions. For a fixed proposal only accounts below threshold can move. -/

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
variable {τ : I → ℝ} {f : ∀ i, Ω i} (ht : D.Pins T N)
variable {y M : ℝ}
include ht

theorem Trial.sensitivity_mean (h : D.Trial s p) (hc : D.Capped s T)
    (hy : 0 ≤ y) (hm : 0 ≤ M) (τ : I → ℝ) (δ : ℝ) (j : I) :
    ∑ l, (h.law l).mean (D.sensitivity s T δ y M τ j l) ≤
      2*y*(2*p*pinCap N*endCount N)*(D.premium T δ y M τ j - 1) := by
  have hp := h.pos
  unfold sensitivity
  simp_rw [Law.sum,Law.scale]
  rw [sum_comm,mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht.factor_total hy hm δ τ j)
    (by unfold pinCap endCount; positivity))
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (ht.factor_nn hy hm _ _ _ _)
  exact (sum_le_sum fun l _ => Law.mono _ fun a => (fresh_nonneg ht s δ τ i l a).2).trans
    (h.end_mean ht hc i (D.high T δ i) (fun _ _ hh => hh.2.1))

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem sensitivity_cell (s : State I V Ω) (hy : 0 ≤ y) (hm : 0 ≤ M)
    (τ : I → ℝ) (δ : ℝ) (j i l : I) (a : Option (Ω l)) :
    D.factor T δ y M τ j i * D.freshCharge s T δ τ i l a ≤
      2*y*M*D.rate T δ j i * D.charge T δ i l a := by
  have hr := ht.rate_nn δ j i
  have hd : 0 ≤ D.charge T δ i l a := ht.bill_nn _ _ _ _
  by_cases he : adding s τ i
  · have hx : exp (y*(τ i-1/200)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hy (sub_nonpos.mpr he.2.le))
    refine mul_le_mul ?_ ?_ (fresh_nonneg ht s δ τ i l a).1 (by positivity)
    · unfold factor
      split
      · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr hx) (by positivity)
      positivity
    rw [charge_split]
    exact (fresh_nonneg ht s δ τ i l a).2.trans (le_add_of_nonneg_right (ht.bill_nn _ _ _ _))
  rw [freshCharge,ite_eq_right he,mul_zero]
  positivity

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem sensitivity_total (s : State I V Ω) (hy : 0 ≤ y) (hm : 0 ≤ M)
    (τ : I → ℝ) (hδ : 0 < δ) (l : I) (a : Option (Ω l)) :
    ∑ j, D.sensitivity s T δ y M τ j l a ≤
      2*y*M*(3*(endCount N*pinCap N)/δ) * ((D.offered l a).card*pinCap N) := by
  have hb : 0 ≤ 3*(endCount N*pinCap N)/δ := by unfold endCount pinCap; positivity
  unfold sensitivity
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht.per_source δ l a) (by positivity))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => (sum_le_sum fun j _ =>
    sensitivity_cell ht s hy hm τ δ j i l a).trans ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (ht.bill_nn _ _ _ _)
  rw [le_div_iff₀ hδ,mul_comm]
  exact ht.rate_col δ i

end Lists

end LinearCycles.ListChoice
end
