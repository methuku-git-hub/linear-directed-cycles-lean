module

public import LinearCycles.InteractiveRound

/-! Bounds for the two residual contributions, from the uniform error in the pair estimate and from distinct proposals. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}
variable {x : Proposals Ω} {R U : Retained V}
    {r : Key V → ℝ} {Z' : V × V → ℕ → ℝ}
    {β : Key V}
variable {P : Law (Proposals Ω)} {Y : Proposals Ω → V × V → ℕ → ℝ}
  {F : Proposals Ω → Key V → ℝ}
  {B' : Board V} {H : Finset (I × I)} {t : State I V Ω} {f : ∀ i, Ω i}
variable {A C u : ℝ} {J : Finset (V × V)} {E : Finset V}
open Pieces (psi)
variable {G : Key V → Proposals Ω → ℝ} {m : Proposals Ω → ℝ}
    {Λ : ∀ i, Law (Option (Ω i))}
    {j₀ : Key V}
variable {l J₀ H₀ w₀ : ℕ} {ι κ : Key V}
variable {b₁ b₂ : Key V → V → ℝ} {H₁ H₂ : Item Ω → Retained V}
    {r₁ : Item Ω → ℝ}
variable {j₁ j₂ : Key V} {Y₁ : Finset (Key V)} {c₁ : Key V → ℝ}
    {g₁ : V → ℝ} {s₀ n₀ : ℕ}
variable {Q : Item Ω → Retained V} {v₀ : V} {t₀ : ℝ}
variable {ℓ : ℕ}
open Filter
variable [Fintype V]
variable {g₂ : V → ℝ} {x₀ y₀ : V}
variable {q' : Item Ω}
namespace Interactive
variable (hi : S.Interactive D B W Λ A N p θ)
include hi

omit [DecidableEq I] in
theorem fog_small : S.fog ≤ trialRate N 2100 := by
  have hh : (5:ℝ) ≤ S.width := by exact_mod_cast hi.geo.order.wide
  have ht : 2*(S.height:ℝ) ≤ 40*S.horizon := by
    unfold horizon
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) S.height),
      Nat.cast_nonneg (α := ℝ) S.height]
  unfold fog
  refine (exp_le_exp.mpr (neg_le_neg ht)).trans ?_
  rw [hi.high]
  exact top_tiny (by linarith only [hi.size.large])

omit [DecidableEq I] in
theorem fog_cost : (N:ℝ)^2 * (scaleCost S.height ^ 2 * (6*p*S.fog)) ≤ p * trialRate N 1000 := by
  have hc : scaleCost S.height ≤ (N:ℝ) := by rw [hi.high]; exact hi.mixed.cost
  have hp := hi.intensity.trans hi.rate
  have hn := pow_le_pow_left₀ (scale_pos _).le hc 2
  have hf : 0 ≤ S.fog := (exp_pos _).le
  have ht := mul_le_mul hn hi.fog_small hf (sq_nonneg _)
  have hk := rate_gap (m := 1000) (b := 4) (d := 2100) hi.size.large (by norm_num)
  have hr : 0 ≤ trialRate N 2100 := hf.trans hi.fog_small
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (N:ℝ)^2 * (6*p)),
    mul_le_mul_of_nonneg_left hk hp,show 0 ≤ p * (N:ℝ)^4 * trialRate N 2100 by positivity]

theorem independent_cost (hb : ∀ v, 0 ≤ g₁ v) (hm : ∑ v, g₁ v ≤ (N:ℝ)^2) (q : Item Ω) :
    4 * (independent Λ).mean (D.impact (S.listVector D B W q)) *
      (independent Λ).mean (D.impact g₁) ≤ p * trialRate N 1000 := by
  have hp := hi.intensity.trans hi.rate
  have h₁ := (impact_bound (hi.toPrepared.list_nn q) hi.load).trans
    (mul_le_mul_of_nonneg_left (hi.toPrepared.list_mass q) hi.intensity)
  have h₂ := (impact_bound hb hi.load).trans (mul_le_mul_of_nonneg_left hm hi.intensity)
  have h₃ := mul_le_mul
    (h₁.trans (mul_le_mul_of_nonneg_right hi.rate (sq_nonneg _)))
    (h₂.trans (mul_le_mul_of_nonneg_right (hi.rate.trans hi.small) (sq_nonneg _)))
    ((independent Λ).ge_zero (impact_nn hb D)) (by positivity)
  have hk := rate_gap (m := 1000) (b := 4) (d := 2100) hi.size.large (by norm_num)
  have hr := hp.trans hi.small
  linarith only [h₃,mul_le_mul_of_nonneg_left hk hp,
    show 0 ≤ p * (N:ℝ)^4 * trialRate N 2100 by positivity]

omit [DecidableEq I] in
theorem insertion_error (hh : h ≤ S.height) :
    2 * (p * trialRate N 1000) ≤ θ * psi h ^ 4 := by
  have hp := hi.intensity.trans hi.rate
  have hn : 1 ≤ (N:ℝ) := by linarith only [hi.size.large]
  have he : trialRate N 1 ≤ dust N := by
    rw [trialRate,pow_one,one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hu : 8 * trialRate N 1 ≤ psi h ^ 4 :=
    hi.size.thin.trans ((pow_le_pow_of_le_one psi_range.1.le psi_range.2
      (by norm_num : 4 ≤ 19)).trans (pow_le_pow_left₀ psi_range.1.le
        (psi_anti (Nat.cast_nonneg _) (Nat.cast_le.mpr (hh.trans_eq hi.high))) _))
  have ht := mul_le_mul ((mul_le_mul_of_nonneg_left he hp).trans hi.lower) hu
    (by unfold trialRate; positivity) hi.intensity
  have hv : trialRate N 2 = trialRate N 1 * trialRate N 1 := by
    simp [trialRate,sq]
  have hx := mul_le_mul_of_nonneg_left (rate_anti hn (by norm_num : 2 ≤ 1000)) hp
  rw [hv] at hx
  linarith only [ht,hx,show 0 ≤ p * trialRate N 1000 by unfold trialRate; positivity]

end Interactive
end Scheme

end LinearCycles.ListChoice
end
