module

public import LinearCycles.EndInitial

/-! At the chosen powers, both the expected increment and the sum of mean sensitivities cost at most the activation rate times the surcharge times the old excess. -/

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
variable {d B K : ℕ} (hs : EndScale N d)
include ht hs

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem growth_power (hm : 0 ≤ M) (s : State I V Ω) (τ : I → ℝ) (δ : ℝ)
    (l : I) (x : ∀ i, Option (Ω i)) :
    D.rise s T δ (steepness N d) M τ N l x ≤
      surcharge N * (D.premium T δ (steepness N d) M τ l - 1) :=
  (rise_bound ht hs.nn hm hs.slope_small s τ δ l x).trans (mul_le_mul_of_nonneg_right hs.point
    (sub_nonneg.mpr (ht.premium_range _ _ hm _ _).1))

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem premium_double (hm : 0 ≤ M) (s : State I V Ω) (τ : I → ℝ) (δ : ℝ)
    (l : I) (x : ∀ i, Option (Ω i)) :
    D.premium T δ (steepness N d) M (D.update s T δ τ N x) l ≤
      2 * D.premium T δ (steepness N d) M τ l := by
  have hh := (growth_power ht hs hm s τ δ l x).trans
    (mul_le_of_le_one_left (sub_nonneg.mpr (ht.premium_range _ _ hm _ _).1) hs.surcharge_le)
  unfold rise at hh
  linarith only [hh]

namespace Trial
variable (h : D.Trial s p)

theorem expected_growth (hc : D.Capped s T) (hm : 0 ≤ M) (τ : I → ℝ) (δ : ℝ) (l : I) :
    (independent h.law).mean (D.rise s T δ (steepness N d) M τ N l) ≤
      p*surcharge N * (D.premium T δ (steepness N d) M τ l - 1) :=
  (h.rise_mean ht hc hs.nn hm hs.slope_small τ δ l).trans
    (mul_le_mul_of_nonneg_right (hs.mean_margin h.pos) (sub_nonneg.mpr (ht.premium_range _ _ hm _ _).1))

theorem expected_sensitivity (hc : D.Capped s T) (hm : 0 ≤ M) (τ : I → ℝ) (δ : ℝ) (j : I) :
    ∑ l, (h.law l).mean (D.sensitivity s T δ (steepness N d) M τ j l) ≤
      p*surcharge N * (D.premium T δ (steepness N d) M τ j - 1) :=
  (h.sensitivity_mean ht hc hs.nn hm τ δ j).trans
    (mul_le_mul_of_nonneg_right (hs.mean_margin h.pos) (sub_nonneg.mpr (ht.premium_range _ _ hm _ _).1))

end Trial
end Lists

end LinearCycles.ListChoice
end
