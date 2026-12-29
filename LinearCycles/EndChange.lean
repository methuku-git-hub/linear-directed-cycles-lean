module

public import LinearCycles.EndGrowth

/-! One-coordinate changes of the end accounts. Both the threshold and the amount already charged are taken before the new proposals. -/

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

def freshCharge (D : Lists I V Ω) (s : State I V Ω) (T : I → V → ℝ) (δ : ℝ)
    (τ : I → ℝ) (i l : I) (a : Option (Ω l)) :=
  if adding s τ i then D.endPay T δ i l a else 0

def sensitivity (D : Lists I V Ω) (s : State I V Ω) (T : I → V → ℝ) (δ y M : ℝ)
    (τ : I → ℝ) (j l : I) (a : Option (Ω l)) :=
  ∑ i, D.factor T δ y M τ j i * D.freshCharge s T δ τ i l a

theorem exp_movement {a b c : ℝ} (hb : b ≤ 1/2) (hc : 0 ≤ c) (hd : b - a ≤ c) :
    exp b - exp a ≤ 2*c := by
  have he : exp b ≤ 2 := by
    refine (exp_le_exp.mpr hb).trans ((exp_small (by norm_num) le_rfl).trans ?_)
    norm_num
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (a-b)) (exp_pos b).le
  rw [← exp_add,sub_add_cancel] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hd (exp_pos b).le,
    mul_le_mul_of_nonneg_right he hc]

include ht
omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem fresh_nonneg (s : State I V Ω) (δ : ℝ) (τ : I → ℝ) (i l : I) (a : Option (Ω l)) :
    0 ≤ D.freshCharge s T δ τ i l a ∧ D.freshCharge s T δ τ i l a ≤ D.endPay T δ i l a := by
  have h : 0 ≤ D.endPay T δ i l a := ht.bill_nn _ _ _ _
  unfold freshCharge
  split <;> simp [h]

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem sensitivity_nn (s : State I V Ω) (δ : ℝ) (hy : 0 ≤ y) (hm : 0 ≤ M)
    (τ : I → ℝ) (j l : I) (a : Option (Ω l)) :
    0 ≤ D.sensitivity s T δ y M τ j l a :=
  sum_nonneg fun _ _ => mul_nonneg (ht.factor_nn hy hm _ _ _ _)
    (fresh_nonneg ht s δ τ _ _ _).1

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem moved_debit (δ : ℝ) (i l : I) (x z : ∀ i, Option (Ω i))
    (hz : ∀ j, j ≠ l → x j = z j) :
    D.debit T δ i x - D.debit T δ i z ≤ D.endPay T δ i l (x l) := by
  rw [debit,debit,← sum_sub_distrib,sum_eq_single_of_mem l (mem_univ l)]
  · exact sub_le_self _ (ht.bill_nn _ _ _ _)
  exact fun j _ hj => by rw [hz j hj,sub_self]

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem moved_account (s : State I V Ω) (δ : ℝ) (τ : I → ℝ) (i l : I)
    (x z : ∀ i, Option (Ω i)) (hz : ∀ j, j ≠ l → x j = z j) :
    D.increment s T δ τ N x i - D.increment s T δ τ N z i ≤ D.freshCharge s T δ τ i l (x l) := by
  unfold increment freshCharge
  by_cases ha : adding s τ i
  · simp only [ha,↓reduceIte]
    by_cases hv : D.debit T δ i z ≤ allowance N
    · rw [min_eq_left hv]
      exact (sub_le_sub (min_le_left _ _) le_rfl).trans (moved_debit ht δ i l x z hz)
    rw [min_eq_right (le_of_not_ge hv)]
    exact (sub_nonpos.mpr (min_le_right _ _)).trans (ht.bill_nn _ _ _ _)
  simp [ha]

end Lists

end LinearCycles.ListChoice
end
