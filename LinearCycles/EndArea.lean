module

public import LinearCycles.ChargeProduct

/-! Numerical margins for the total charge coming from roots near the end sets and the much smaller uniform bound on the other roots. -/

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

def hitRate (N : ℕ) := (N:ℝ)^(-(6:ℝ)/1000)

structure EndArea (A : ℝ) (N : ℕ) : Prop where
  mixed : MixedScale A N
  charge : ChargeScale N
  near : 100*(1+A)*scaleCost (topIndex N)^3 * endCount N ^ 2 * pinPeak N ≤ hitRate N
  slack : hitRate N ≤ Lists.slack N / 4

theorem end_area (ha : 2 ≤ A) : ∀ᶠ N in atTop, EndArea A N := by
  have hp : 0 < A := by linarith
  filter_upwards [mixed_scale ha,charge_scale,
    scaled_power (by norm_num : (0:ℝ) < 1/1000) (100*(1+A)) (by positivity) 3,
    Sampling.scale_compare 4 (by norm_num : -(6:ℝ)/1000 < -1/50000)] with N hm hn hc hh
  have hN := hn.pos
  refine ⟨hm,hn,?_,by unfold hitRate slack; linarith only [hh]⟩
  have he := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (scale_pos _).le (overhead_large (topIndex N)).2 3)
    (by positivity : 0 ≤ 100*(1+A))).trans hc
  unfold endCount pinPeak hitRate
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ ((N:ℝ)^((1:ℝ)/10000))^2)) (by positivity :
      0 ≤ (N:ℝ)^(-(9:ℝ)/1000))) ?_
  rw [← rpow_mul_natCast (by positivity),← rpow_add hN,← rpow_add hN]
  exact rpow_le_rpow_of_exponent_le (by linarith only [hn.four]) (by norm_num)

theorem hitRate_nn (N : ℕ) : 0 ≤ hitRate N := by unfold hitRate; positivity

theorem charge_tail (hn : 4 ≤ (N:ℝ)) : 100*(N:ℝ)^3 * trialRate N 10 ≤ hitRate N := by
  have hv : 0 ≤ trialRate N 10 := by unfold trialRate; positivity
  have hu := large_rate_gap (m := 1) (b := 3) (k := 10) hn (by norm_num)
  have hh : trialRate N 1 ≤ hitRate N := by
    rw [trialRate,pow_one,one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by linarith only [hn]) (by norm_num)
  linarith only [hu,hh,show 0 ≤ (N:ℝ)^3 * trialRate N 10 by positivity]

theorem EndArea.budget (hn : EndArea A N) (hp : 0 ≤ p) (hu : p ≤ trialRate N 2100) :
    9 * ((1+A)*(endCount N * (scaleCost (topIndex N)^3 * (2*p*endCount N*pinPeak N))) +
       (N:ℝ)^2 * (scaleCost (topIndex N)*(p*trialRate N 10)) +
       2 * (p*(N:ℝ)^2) * (p*(N:ℝ))) ≤ p * hitRate N := by
  have hh := hn.charge.four
  have hl : 1 ≤ (N:ℝ) := by linarith only [hh]
  have ht := hp.trans (hu.trans (rate_anti hl (by norm_num : 10 ≤ 2100)))
  have he := mul_le_mul_of_nonneg_left hn.mixed.cost (by positivity : 0 ≤ (N:ℝ)^2*(p*trialRate N 10))
  have hx := mul_le_mul_of_nonneg_left (hu.trans (rate_anti hl (by norm_num : 10 ≤ 2100)))
    (by positivity : 0 ≤ p*(N:ℝ)^3)
  linarith only [he,hx,mul_le_mul_of_nonneg_left hn.near hp,
    mul_le_mul_of_nonneg_left (charge_tail hh) hp,mul_nonneg hp (hitRate_nn N)]

end Scheme

end LinearCycles.ListChoice
end
