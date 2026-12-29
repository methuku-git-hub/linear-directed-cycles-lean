module

public import LinearCycles.EndRates

/-! The probability of a forbidden proposal is at most the activation probability times the capped exponential sum. -/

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

omit [Fintype I] [Fintype V] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem contact_site (he : 0 < D.endPay T δ i l a) :
    ∃ v ∈ D.offered l a, D.high T δ i l v := by
  obtain ⟨v,hv,hg⟩ := exists_ne_zero_of_sum_ne_zero he.ne'
  refine ⟨v,hv,?_⟩
  by_contra hn
  simp [hn] at hg

namespace Trial
variable (h : D.Trial s p)
include ht

theorem bad_contact (hc : D.Capped s T) (δ : ℝ) (l i : I) :
    (h.law l).prob (fun a => 0 < D.endPay T δ i l a) ≤ p * D.rate T δ l i := by
  rw [rate,← mul_assoc,Finset.mul_sum]
  refine Tour.Mix.union_cost _ _ _ (fun v a => v ∈ D.offered l a) _ ?_ ?_
  · intro a ha
    obtain ⟨v,hv,hh⟩ := contact_site ha
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hh⟩,hv⟩
  intro v hv
  have hp := h.pos
  have hh := hc.bound ht (mem_filter.mp hv).2.2.1
  exact (h.site l v).trans (mul_le_mul (by linarith only [hp]) hh (D.site_nn _ _ _) (by positivity))

theorem future_bound (hc : D.Capped s T) (hy : 0 ≤ y) (δ : ℝ) (τ : I → ℝ) (l : I) :
    (h.law l).prob (D.forbidden s T δ τ l) ≤ p * D.future T δ y τ l := by
  rw [future,Finset.mul_sum]
  refine Tour.Mix.union_cost _ _ _ (fun i a => locked s τ i ∧ 0 < D.endPay T δ i l a) _
    (fun a ⟨i,hi,hv⟩ => ⟨i,mem_univ _,hi,hv⟩) ?_
  intro i _
  by_cases he : locked s τ i
  · refine le_trans ?_ ((h.bad_contact ht hc δ l i).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (ht.rate_nn δ l i)
        (one_le_exp_iff.mpr (mul_nonneg hy (sub_nonneg.mpr he.2)))) h.pos.le))
    simp [he]
  simp only [he,false_and,Law.prob,↓reduceIte,Law.mean_const]
  exact mul_nonneg h.pos.le (mul_nonneg (ht.rate_nn _ _ _) (exp_pos _).le)

omit ht [Fintype I] [Fintype V] in
theorem active_bound (T : I → V → ℝ) (δ : ℝ) (τ : I → ℝ) (l : I) :
    (h.law l).prob (D.forbidden s T δ τ l) ≤ p := by
  refine le_trans ?_ (show (h.law l).prob (fun a => a ≠ none) ≤ p by
    rw [h.active_prob]; split <;> [exact le_rfl; exact h.pos.le])
  refine Law.mono _ fun a => ?_
  cases a
  · simp [forbidden,endPay,bill,offered]
  simp only [Option.some_ne_none,ne_eq,not_false_eq_true,↓reduceIte]
  split <;> norm_num

theorem forbidden_bound (hc : D.Capped s T) (hy : 0 ≤ y) (δ : ℝ) (τ : I → ℝ) (l : I) :
    (h.law l).prob (D.forbidden s T δ τ l) ≤ p * D.chance T δ y τ l := by
  rw [chance,mul_min_of_nonneg _ _ h.pos.le,mul_one]
  exact le_min (h.active_bound T δ τ l) (h.future_bound ht hc hy δ τ l)

theorem clash_bound (hN : ChargeScale N) (hs : D.Short N) (hc : D.Capped s T) (hp : h.Sparse)
    (hy : 0 ≤ y) (δ : ℝ) (τ : I → ℝ) (l : I) :
    Rejection.incidence h.law (D.clashes T δ (heavyCut N) (D.forbidden s T δ τ)) l ≤
      p * D.chance T δ y τ l + p^2 * (N:ℝ)^43 :=
  (h.incidence_bound ht hN hs hc hp δ _ l).trans
    (add_le_add (h.forbidden_bound ht hc hy δ τ l) le_rfl)

end Trial

end Lists

end LinearCycles.ListChoice
end
