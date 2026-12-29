module

public import LinearCycles.ActivationLoss

/-! Bound the first moment of the actual score statistic after the activation mask, the rejection budget and the centered signal increments. -/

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


theorem mask_arithmetic (hn : EndArea A N) (hc : Clock N p) (hx : 0 ≤ u) (hx' : u ≤ 1) :
    (u * maskLimit N p + 3*rejectionBudget N p u) / (1-pace N p) - u ≤
      p * trialRate N 210 := by
  have hp := hc.positive
  have hv : 0 ≤ trialRate N 2000 := by unfold trialRate; positivity
  have hx₁ := mul_le_mul_of_nonneg_right hn.slack (mul_nonneg hx hp.le)
  have hx₂ := mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ p*trialRate N 2000)
  have hu := rate_anti (N := N) (by linarith only [hc.large]) (by norm_num : 300 ≤ 2000)
  have hd := rate_gap (m := 210) (b := 0) (d := 300) hn.charge.four (by norm_num)
  rw [pow_zero,mul_one] at hd
  have ht := hv.trans hu
  have hh := mul_le_mul_of_nonneg_right hc.decay.1 (by unfold trialRate; positivity :
    0 ≤ p * trialRate N 210)
  have hs : 0 ≤ u*p*slack N := by unfold slack; positivity
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith only [hc.decay.1] : 0 < 1-pace N p)]
  unfold maskLimit rejectionBudget pace
  unfold pace at hh
  linarith only [hx₁,hx₂,hs,hh,mul_le_mul_of_nonneg_left hu hp.le,
    mul_le_mul_of_nonneg_left hd hp.le,mul_nonneg hp.le ht]

omit [Fintype V] in
theorem error_eq (S : Scheme V) (D : Lists I V Ω) (B : Board V) (s : State I V Ω)
    (P : Law (Proposals Ω)) (T : I → V → ℝ) (N : ℕ) (p : ℝ) (a : V × V) (x : Proposals Ω) :
    S.errorAt D B s P T N p a x =
      (S.maskedSum D B s.item P T N a x + 3*rejectionBudget N p (S.share D B s.item a)) /
        (1-pace N p) - S.share D B s.item a -
          ∑ h ∈ S.steps a, P.center (S.inputs D B s.item P ⟨a,h⟩) x := by
  simp only [errorAt,statistic,proxy,nextSignal,add_sub_cancel_left]
  rfl

omit [Fintype V] in
theorem error_mean (S : Scheme V) (D : Lists I V Ω) (B : Board V) (s : State I V Ω)
    (P : Law (Proposals Ω)) (T : I → V → ℝ) (N : ℕ) (p : ℝ) (a : V × V) :
    P.mean (S.errorAt D B s P T N p a) =
      (P.mean (S.maskedSum D B s.item P T N a) + 3*rejectionBudget N p (S.share D B s.item a)) /
        (1-pace N p) - S.share D B s.item a := by
  rw [funext (S.error_eq D B s P T N p a)]
  simp only [Law.minus,div_eq_mul_inv,Law.scale_right,Law.plus,Law.mean_const,Law.sum,
    Law.center_mean,sum_const_zero,sub_zero]

theorem Round.first {ha : D.Trial s p} (hr : S.Round D B T A N p θ s ha) (a : V × V) :
    (independent ha.law).mean (S.errorAt D B s (independent ha.law) T N p a) ≤
      p * trialRate N 210 := by
  have hu := share_range hr.board hr.weight S D a
  rw [error_mean]
  exact le_trans (sub_le_sub (div_le_div_of_nonneg_right
    (add_le_add (hr.mask_sum a) le_rfl) (by linarith only [hr.clock.decay.1])) le_rfl)
    (mask_arithmetic hr.area hr.clock hu.1 hu.2)

end Scheme

end LinearCycles.ListChoice
end
