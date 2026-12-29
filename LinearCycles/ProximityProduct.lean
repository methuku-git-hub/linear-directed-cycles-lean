module

public import LinearCycles.EndArea

/-! A common mixed moment estimate for activation and exposure. The local probability is used only at roots near an end set. -/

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

variable {J₁ : ∀ i, Option (Ω i) → ℝ}

theorem Smooth.proximity (hi : S.Smooth D B W Λ T A N p θ) (hn : EndArea A N)
    (hf : S.FewEnds D N) (hj : ∀ l o, 0 ≤ J₁ l o)
    (hm : ∑ l, (Λ l).mean (J₁ l) ≤ p*(N:ℝ))
    (hu : ∀ v, D.jointCharge Λ J₁ v ≤ 2*p*endCount N*pinPeak N)
    (hd : ∀ v, (∀ z ∈ D.ends i, S.horizon < S.metric.dist v z) →
      D.jointCharge Λ J₁ v ≤ p * trialRate N 10) (q : Item Ω) :
    9 * (independent Λ).mean (fun x => D.tally (independent Λ) (S.listVector D B W q) x *
      (∑ l, J₁ l (x l))) ≤ p * hitRate N := by
  have hp := hi.intensity.trans hi.rate
  have hq := hi.toPrepared.list_nn q
  have h₁ := hi.toPrepared.near_charge hf (by unfold pinPeak endCount; positivity :
    0 ≤ 2*p*endCount N*pinPeak N) (by unfold trialRate; positivity : 0 ≤ p * trialRate N 10) hu hd q
  rw [hi.high] at h₁
  have h₂ := (impact_bound hq hi.load).trans
    ((mul_le_mul_of_nonneg_left (hi.toPrepared.list_mass q) hi.intensity).trans
      (mul_le_mul_of_nonneg_right hi.rate (sq_nonneg _)))
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)) hm
    (sum_nonneg fun l _ => (Λ l).ge_zero (hj l)) (by positivity)
  refine (mul_le_mul_of_nonneg_left ((tally_charge hq hj D Λ).trans (add_le_add h₁ h₃))
    (by norm_num : (0:ℝ) ≤ 9)).trans (hn.budget hp hi.small)

theorem Smooth.remote (hi : S.Smooth D B W Λ T A N p θ) :
    (θ*exp (-S.horizon) + 6*p*S.fog)*endCount N ≤ p * trialRate N 10 := by
  have hp := hi.intensity.trans hi.rate
  have hh : (5:ℝ) ≤ S.width := by exact_mod_cast hi.geo.order.wide
  have hu : 2*(S.height:ℝ) ≤ S.horizon := by
    unfold horizon
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) S.height),
      Nat.cast_nonneg (α := ℝ) S.height]
  have ht : exp (-S.horizon) ≤ trialRate N 2100 := by
    refine (exp_le_exp.mpr (neg_le_neg hu)).trans ?_
    rw [hi.high]
    exact top_tiny (by linarith only [hi.size.large])
  have hw := mul_le_mul hi.rate ht (exp_pos _).le hp
  have hv := mul_le_mul_of_nonneg_left hi.toInteractive.fog_small (by positivity : 0 ≤ 6*p)
  have hx := (exp_pos (-S.horizon)).le.trans ht
  have hz := mul_le_mul hi.charge.end_count
    (show θ*exp (-S.horizon)+6*p*S.fog ≤ 7*p*trialRate N 2100 by linarith only [hw,hv])
    (by have := hi.intensity; unfold fog; positivity) (Nat.cast_nonneg (α := ℝ) _)
  have hg := rate_gap (m := 10) (b := 1) (d := 2100) hi.size.large (by norm_num)
  rw [pow_one] at hg
  linarith only [hz,mul_le_mul_of_nonneg_left hg hp,show 0 ≤ p*N*trialRate N 2100 by positivity]

end Scheme

end LinearCycles.ListChoice
end
