module

public import LinearCycles.FeedbackHeight

/-! Convert the asymptotic estimates on the prescribed height into explicit hypotheses for the mixed moment and tail bounds. -/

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

theorem scaled_power {ε : ℝ} (he : 0 < ε) (C : ℝ) (hc : 0 ≤ C) (b : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * overhead (topIndex N)^b ≤ (N:ℝ)^ε := by
  filter_upwards [overhead_power (half_pos he) b,
    Sampling.scale_compare C (half_lt_self he)] with N hh hc'
  exact (mul_le_mul_of_nonneg_left hh hc).trans hc'

theorem scaled_linear (C : ℝ) (hc : 0 ≤ C) (b : ℕ) :
    ∀ᶠ N : ℕ in atTop, C * overhead (topIndex N)^b ≤ (N:ℝ) := by
  simpa only [rpow_one] using scaled_power zero_lt_one C hc b

theorem cost_estimate (ha : 2 ≤ A) (u : ℝ) (hu : 0 ≤ u) (h : ℕ) :
    sumCost A u h ≤ u * ((1+A)*overhead h ^ 3) := by
  have hp : 0 < A := by linarith
  have hh := scale_pos h
  have hn : 1 ≤ overhead h := (by simp : (1:ℝ) ≤ 1+h).trans (overhead_large _).1
  have he : (h:ℝ) ≤ overhead h := (le_add_of_nonneg_left zero_le_one).trans (overhead_large h).1
  have ht : (h:ℝ)^2 * scaleCost h ≤ overhead h ^ 3 := by
    rw [pow_succ _ 2]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) he _) (overhead_large h).2
      hh.le (sq_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hu
  linarith only [mul_le_mul_of_nonneg_left ht hp.le,one_le_pow₀ hn (n := 3)]

theorem inverse_bound (h : ℕ) : 1 ≤ overhead h ^ 10 * psi h ^ 19 := by
  have hp := (psi_range (u := h)).1
  have he : scaleCost h ^ 10 * psi h ^ 20 = 1 := by
    rw [scaleCost,inv_pow,← pow_mul]
    exact inv_mul_cancel₀ (pow_ne_zero _ hp.ne')
  exact he.ge.trans (mul_le_mul (pow_le_pow_left₀ (scale_pos _).le (overhead_large h).2 10)
    (pow_le_pow_of_le_one hp.le psi_range.2 (by omega)) (pow_nonneg hp.le _)
    (pow_nonneg ((scale_pos _).le.trans (overhead_large h).2) _))

structure MomentScale (A : ℝ) (N : ℕ) : Prop where
  large : 4 ≤ (N:ℝ)
  length : A ≤ N
  mass : 12 * sumCost A (A*N) (topIndex N) ≤ (N:ℝ)^2
  thin : 8 * trialRate N 1 ≤ psi (topIndex N) ^ 19

theorem moment_scale (ha : 2 ≤ A) : ∀ᶠ N in atTop, MomentScale A N := by
  have hp : 0 < A := by linarith
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop ⌈A⌉₊,
    scaled_linear (12*A*(1+A)) (by positivity) 3,scaled_linear 8 (by norm_num) 10] with N hn hh hm ht
  have hn' : 4 ≤ (N:ℝ) := by exact_mod_cast hn
  have hr : 0 < (N:ℝ) := by linarith
  refine ⟨hn',(Nat.le_ceil _).trans (Nat.cast_le.mpr hh),?_,?_⟩
  · linarith only [cost_estimate ha (A*N) (by positivity) (topIndex N),
      mul_le_mul_of_nonneg_right hm hr.le]
  rw [trialRate,pow_one,← mul_div_assoc,mul_one,div_le_iff₀ hr]
  linarith only [inverse_bound (topIndex N),mul_le_mul_of_nonneg_right ht
    (pow_nonneg (psi_range (u := topIndex N)).1.le 19)]

end Scheme

end LinearCycles.ListChoice
end
