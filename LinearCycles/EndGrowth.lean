module

public import LinearCycles.EndExponential

/-! Pointwise and mean growth of the penalty for a family at risk of being forbidden. -/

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

def rise (D : Lists I V Ω) (s : State I V Ω) (T : I → V → ℝ) (δ y M : ℝ)
    (τ : I → ℝ) (N : ℕ) (l : I) (x : ∀ i, Option (Ω i)) :=
  D.premium T δ y M (D.update s T δ τ N x) l - D.premium T δ y M τ l

include ht
omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem rise_nn (hy : 0 ≤ y) (hm : 0 ≤ M) (s : State I V Ω) (τ : I → ℝ) (δ : ℝ)
    (l : I) (x : ∀ i, Option (Ω i)) : 0 ≤ D.rise s T δ y M τ N l x :=
  sub_nonneg.mpr (ht.premium_mono hy hm δ l (fun i =>
    le_add_of_nonneg_right (increment_range ht s τ δ x i).1))

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem rise_upper (hy : 0 ≤ y) (hm : 0 ≤ M) (hs : y*allowance N ≤ 1/2)
    (s : State I V Ω) (τ : I → ℝ) (δ : ℝ) (l : I) (x : ∀ i, Option (Ω i)) :
    D.rise s T δ y M τ N l x ≤
      ∑ i, D.factor T δ y M τ l i * D.increment s T δ τ N x i :=
  ht.premium_delta hy hm δ l τ _ (fun i => (increment_range ht s τ δ x i).1)
    (fun i => (mul_le_mul_of_nonneg_left (increment_range ht s τ δ x i).2.1 hy).trans hs)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem rise_bound (hy : 0 ≤ y) (hm : 0 ≤ M) (hs : y*allowance N ≤ 1/2)
    (s : State I V Ω) (τ : I → ℝ) (δ : ℝ) (l : I) (x : ∀ i, Option (Ω i)) :
    D.rise s T δ y M τ N l x ≤
      2*y*allowance N*(D.premium T δ y M τ l - 1) := by
  refine (rise_upper ht hy hm hs s τ δ l x).trans ?_
  rw [mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht.factor_total hy hm δ τ l)
    (by unfold allowance; positivity))
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (increment_range ht s τ δ x i).2.1
    (ht.factor_nn hy hm _ _ _ _)

namespace Trial
variable (h : D.Trial s p)

theorem rise_mean (hc : D.Capped s T) (hy : 0 ≤ y) (hm : 0 ≤ M) (hs : y*allowance N ≤ 1/2)
    (τ : I → ℝ) (δ : ℝ) (l : I) :
    (independent h.law).mean (D.rise s T δ y M τ N l) ≤
      2*y*(2*p*pinCap N*endCount N)*(D.premium T δ y M τ l - 1) := by
  have hp := h.pos
  refine ((independent h.law).mono (rise_upper ht hy hm hs s τ δ l)).trans ?_
  rw [Law.sum,mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht.factor_total hy hm δ τ l)
    (by unfold pinCap endCount; positivity))
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Law.scale]
  refine mul_le_mul_of_nonneg_left ?_ (ht.factor_nn hy hm _ _ _ _)
  refine (Law.mono _ (fun x => (increment_range ht s τ δ x i).2.2)).trans ?_
  unfold debit
  rw [sum_mean]
  exact h.end_mean ht hc i (D.high T δ i) (fun _ _ hh => hh.2.1)

end Trial
end Lists

end LinearCycles.ListChoice
end
