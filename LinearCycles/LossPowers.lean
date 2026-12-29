module

public import LinearCycles.FamilyCharges

/-! Power margins used in the weighted rejection test. The density and activation exponents remain separate. -/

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

def rejectionBudget (N : ℕ) (p x : ℝ) :=
  (p-pace N p)*x/10 + p * trialRate N 300

structure LossScale (S : Scheme V) (N K B₁ d : ℕ) : Prop where
  charge : ChargeScale N
  multiplier : S.inflation N ≤ (N:ℝ)^K
  high : 200 ≤ K
  slow : 350 ≤ B₁
  sparse : B₁+315 ≤ d/2

theorem rate_gap {m b : ℕ} (hn : 4 ≤ (N:ℝ)) (he : m+b+3 ≤ d) :
    20*(N:ℝ)^b * trialRate N d ≤ trialRate N m := by
  have hp : 0 < (N:ℝ) := by linarith
  have hh : 20 ≤ (N:ℝ)^3 :=
    le_trans (by norm_num : (20:ℝ) ≤ 4^3) (pow_le_pow_left₀ (by norm_num) hn 3)
  rw [trialRate,trialRate,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith only [hn] : 1 ≤ (N:ℝ)) he)
  rw [pow_add,pow_add]
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (N:ℝ)^m * (N:ℝ)^b)]

theorem budget_min (hn : 0 < (N:ℝ)) (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) :
    0 < p * trialRate N 300 ∧ p * trialRate N 300 ≤ rejectionBudget N p x := by
  have hs : 0 ≤ slack N := by unfold slack; positivity
  have hh : 0 ≤ p-pace N p := by unfold pace; linarith only [mul_nonneg hp.le hs]
  exact ⟨by unfold trialRate; positivity,le_add_of_nonneg_left (by positivity)⟩

namespace LossScale
variable (hs : S.LossScale N K B₁ d)
include hs

theorem rate (m : ℕ) : 0 < trialRate N m := by
  have := hs.charge.pos
  unfold trialRate
  positivity

theorem peak :
    S.inflation N * trialRate N (d/2+K) ≤ trialRate N (d/2) := by
  refine le_trans (mul_le_mul_of_nonneg_right hs.multiplier (hs.rate _).le) ?_
  have hp := hs.charge.pos
  unfold trialRate
  rw [pow_add]
  exact le_of_eq (by field_simp)

theorem rare {t : ℝ} (he : priceScale N K * t ≤ S.inflation N * (N:ℝ)^(2*K)) :
    t ≤ trialRate N 400 := by
  have hp := hs.charge.pos
  have ht := hs.high
  refine le_of_mul_le_mul_left (he.trans ?_) (show 0 < priceScale N K by unfold priceScale; positivity)
  refine (mul_le_mul_of_nonneg_right hs.multiplier (by positivity : 0 ≤ (N:ℝ)^(2*K))).trans ?_
  rw [priceScale,trialRate,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by linarith only [hs.charge.four]) (by omega)

theorem small : trialRate N B₁ * (N:ℝ)^43 ≤ trialRate N 300/20 := by
  have hv := rate_gap (m := 300) (b := 43) hs.charge.four
    (show 300 + 43 + 3 ≤ B₁ from le_trans (by decide) hs.slow)
  linarith only [hv]

theorem high_power : trialRate N 400 ≤ trialRate N 300/20 := by
  have hv := rate_gap (d := 400) (m := 300) (b := 0) hs.charge.four (by decide)
  linarith only [hv]

end LossScale
end Scheme

end LinearCycles.ListChoice
end
