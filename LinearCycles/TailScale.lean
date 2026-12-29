module

public import LinearCycles.MomentScale

/-! An activation rate of at most the inverse 2100th power suffices for both insertion moment estimates at the prescribed height. -/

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
variable (hn : MomentScale A N) (ht : 0 ≤ θ) (hp : θ ≤ p) (hs : p ≤ trialRate N 2100)

theorem rate_anti (hb : 1 ≤ (N:ℝ)) (hh : k ≤ h) : trialRate N h ≤ trialRate N k :=
  one_div_le_one_div_of_le (by have : 0 < (N:ℝ) := zero_lt_one.trans_le hb; positivity)
    (pow_le_pow_right₀ hb hh)

theorem top_tiny (hb : 1 ≤ (N:ℝ)) :
    exp (-(2*(topIndex N:ℝ))) ≤ trialRate N 2100 := by
  have hu : 0 < (N:ℝ) := zero_lt_one.trans_le hb
  rw [exp_neg,trialRate,one_div]
  refine inv_anti₀ (by positivity) ?_
  nth_rw 1 [← exp_log hu]
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [log_nonneg hb,top_lower N]

include hn ht hp hs

omit ht in
theorem MomentScale.ordinary : 8*θ ≤ psi (topIndex N)^19 := by
  have he := rate_anti (N := N) (by linarith only [hn.large]) (by norm_num : 1 ≤ 2100)
  linarith only [hp,hs,hn.thin,he]

theorem MomentScale.tail :
    A*N * exp (-(2*(topIndex N:ℝ))) * θ * (N:ℝ)^2 + 4*θ^2*(N:ℝ)^4 ≤
      p * trialRate N 2000 := by
  have h₁ : 1 ≤ (N:ℝ) := by linarith only [hn.large]
  have h₂ := top_tiny h₁
  have h₃ : A*N ≤ (N:ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hn.length (by positivity)
  have h₄ := ht.trans hp
  have h₅ := mul_le_mul (mul_le_mul h₃ h₂ (exp_pos _).le (sq_nonneg _)) hp ht
    (mul_nonneg (sq_nonneg _) ((exp_pos _).le.trans h₂))
  have h₆ : θ^2 ≤ p*trialRate N 2100 := by
    rw [sq]
    exact mul_le_mul hp (hp.trans hs) ht h₄
  have h₇ := rate_gap hn.large (by norm_num : 2000+4+3 ≤ 2100)
  have h₈ := mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ (N:ℝ)^4)
  linarith only [mul_le_mul_of_nonneg_right h₅ (sq_nonneg (N:ℝ)),h₈,
    mul_le_mul_of_nonneg_left h₇ h₄, mul_nonneg (sq_nonneg θ) (by positivity : 0 ≤ (N:ℝ)^4)]

omit ht in
theorem MomentScale.total : 2*θ*(N:ℝ)^2 ≤ 1/6 := by
  have hu := rate_gap (m := 0) (b := 2) (d := 2100) hn.large (by norm_num)
  simp only [trialRate,pow_zero,div_one] at hu
  unfold trialRate at hs
  linarith only [hu,mul_le_mul_of_nonneg_right (hp.trans hs) (sq_nonneg (N:ℝ))]

end Scheme

end LinearCycles.ListChoice
end
