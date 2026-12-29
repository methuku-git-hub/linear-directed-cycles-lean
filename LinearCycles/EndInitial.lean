module

public import LinearCycles.EndScale

/-! Propagate the parameter order to the initial exponential weights and the maximum column cost. -/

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

theorem rate_four (N : ℕ) (B : ℕ) : (trialRate N B)^4 = 1 / (N:ℝ)^(4*B) := by
  unfold trialRate
  rw [div_pow,one_pow,mul_comm 4 B,pow_mul]

include hs in
theorem EndScale.matrix_cap : 3*(endCount N*pinCap N) ≤ (N:ℝ) := by
  have hp : 0 ≤ endCount N := by unfold endCount; positivity
  linarith only [hs.charge.load,hp,mul_le_of_le_one_right hp hs.charge.cap]

include hs ht
omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem initial_premium (hb : 5*K + (4*B+1) ≤ 50*(d+1)) (l : I) :
    D.premium T ((trialRate N B)^4) (steepness N d) (priceScale N K) (fun _ => 0) l ≤ 2 := by
  have hp := hs.charge.pos
  have hh : (∑ i, D.rate T ((trialRate N B)^4) l i) ≤ (N:ℝ)^(4*B+1) := by
    have hu := (ht.rate_row ((trialRate N B)^4) l).trans hs.matrix_cap
    rw [rate_four N B,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)] at hu
    rw [pow_succ (N:ℝ) (4*B),mul_comm ((N:ℝ)^(4*B)),rate_four N B,one_div]
    exact hu
  suffices priceScale N K * D.chance T ((trialRate N B)^4) (steepness N d) (fun _ => 0) l ≤ 1 by
    unfold premium
    linarith only [this]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by unfold priceScale; positivity)).trans ?_
  simp only [future,hs.initial_exp,← Finset.sum_mul,← mul_assoc]
  rw [mul_one_div,div_le_iff₀ (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_left hh (by unfold priceScale; positivity)).trans ?_
  rw [priceScale,← pow_add]
  exact pow_le_pow_right₀ hs.one hb

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem sensitivity_cap (hshort : D.Short N) (s : State I V Ω) (K B : ℕ)
    (τ : I → ℝ) (l : I) (a : Option (Ω l)) :
    ∑ j, D.sensitivity s T ((trialRate N B)^4) (steepness N d) (priceScale N K) τ j l a ≤
      (N:ℝ)^(5*K+4*B+4) := by
  have hp := hs.charge.pos
  have hx := hs.nn
  have hm : 0 ≤ priceScale N K := by unfold priceScale; positivity
  have ha : ((D.offered l a).card:ℝ) ≤ (N:ℝ)^2 := by
    cases a
    · simp [offered]
    exact hshort.length _ _
  have hb := (mul_le_of_le_one_right (Nat.cast_nonneg _) hs.charge.cap).trans ha
  refine (sensitivity_total ht s hx hm τ (by have := hs.rate_pos B; positivity) l a).trans ?_
  rw [rate_four,one_div,div_inv_eq_mul]
  have hh : 2 * steepness N d ≤ (N:ℝ) := by linarith only [hs.log,hx]
  have hd : 0 ≤ 3*(endCount N*pinCap N) := by unfold endCount pinCap; positivity
  have hc := mul_le_mul (mul_le_mul_of_nonneg_right hh hm)
    (mul_le_mul_of_nonneg_right hs.matrix_cap (by positivity : 0 ≤ (N:ℝ)^(4*B)))
    (by positivity) (by positivity)
  refine (mul_le_mul hc hb (by unfold pinCap; positivity) (by positivity)).trans_eq ?_
  rw [pow_add,pow_add,priceScale]
  ring

end Lists

end LinearCycles.ListChoice
end
