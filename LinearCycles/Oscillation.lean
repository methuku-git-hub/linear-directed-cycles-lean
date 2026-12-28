module

public import LinearCycles.CommonFuture

/-! Conditional oscillations with nonconstant costs attached to individual
coordinate outcomes. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

section
variable {α : Type} [Fintype α] (p : Law α) {b : ℝ} (g c : α → ℝ)

theorem abs_mean_le {h : α → ℝ} {B : ℝ} (h₀ : ∀ x, |h x| ≤ B) : |p.mean h| ≤ B := by
  rw [abs_le]
  exact ⟨(p.mean_const (-B)).symm.le.trans (p.mono fun x => (abs_le.mp (h₀ x)).1),
    (p.mono (g := fun _ => B) (fun x => (abs_le.mp (h₀ x)).2)).trans_eq (p.mean_const _)⟩

theorem oscillation_jump (hb : ∀ a, c a ≤ b)
    (hd : ∀ a a', |g a - g a'| ≤ c a + c a') (a : α) :
    |g a - p.mean g| ≤ 2*b := by
  have hm := p.abs_mean_le (h := fun a' => g a - g a') (B := 2*b)
    (fun a' => (hd a a').trans (by linarith [hb a,hb a']))
  rwa [minus,mean_const] at hm

theorem oscillation_variance (hb : ∀ a, c a ≤ b)
    (hd : ∀ a a', |g a - g a'| ≤ c a + c a') :
    p.mean (fun a => (g a - p.mean g)^2) ≤ 2*b * p.mean c := by
  have h (a a' : α) : (g a - g a')^2 ≤ 2*b * (c a + c a') := by
    rw [← sq_abs,sq]
    have h₁ := hd a a'
    exact mul_le_mul (h₁.trans (by linarith [hb a,hb a'])) h₁ (abs_nonneg _)
      (by linarith [abs_nonneg (g a - g a'),hb a,hb a'])
  have hh := p.mono fun a => p.mono (h a)
  simp only [centered_variance,scale,plus,mean_const] at hh
  linarith

theorem centered_exponential {B V θ : ℝ} (hB : ∀ a, |g a - p.mean g| ≤ B)
    (hV : p.mean (fun a => (g a - p.mean g)^2) ≤ V)
    (ht : 0 ≤ θ) (ht' : θ*B ≤ 1) :
    p.mean (fun a => Real.exp (θ * (g a - p.mean g))) ≤ Real.exp (θ^2 * V) := by
  have he (a : α) :
      Real.exp (θ * (g a - p.mean g)) ≤
        1 + θ * (g a - p.mean g) + θ^2 * (g a - p.mean g)^2 := by
    have hs : |θ * (g a - p.mean g)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left (hB a) ht).trans ht'
    have hu := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hs)
    rw [mul_pow] at hu
    linarith
  refine (p.mono he).trans ?_
  rw [plus,plus,scale,scale,minus,mean_const,mean_const,sub_self,mul_zero,add_zero]
  linarith [Real.add_one_le_exp (θ^2 * V),mul_le_mul_of_nonneg_left hV (sq_nonneg θ)]

theorem osc_exponential {θ : ℝ} (hb : ∀ a, c a ≤ b)
    (hd : ∀ a a', |g a - g a'| ≤ c a + c a') (ht : 0 ≤ θ) (ht' : θ*(2*b) ≤ 1)
    (r : ℝ) :
    p.mean (fun a => Real.exp (θ*g a + r)) ≤
      Real.exp (θ*p.mean g + r + θ^2*(2*b*p.mean c)) := by
  have h := p.centered_exponential g (p.oscillation_jump g c hb hd)
    (p.oscillation_variance g c hb hd) ht ht'
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [← scale]
  apply mono
  intro a
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end

def Oscillates (f : (∀ i, Ω i) → ℝ) (c : ∀ i, Ω i → ℝ) :=
  ∀ (j : ι) (x : ∀ i, Ω i) (a a' : Ω j),
    |f (Function.update x j a) - f (Function.update x j a')| ≤ c j a + c j a'

theorem coupled_oscillation {f : (∀ i, Ω i) → ℝ} {c : ∀ i, Ω i → ℝ}
    (ho : Oscillates f c) (S : Finset ι) (x : ∀ i, Ω i) (j : ι) (a a' : Ω j) :
    |(reveal P (insert j S) (Function.update x j a)).mean f -
      (reveal P (insert j S) (Function.update x j a')).mean f| ≤ c j a + c j a' := by
  rw [common_future,common_future,← minus]
  apply abs_mean_le
  intro y
  have he (d : Ω j) : pin (insert j S) (Function.update x j d) y =
      Function.update (pin S x y) j d := by
    funext i
    by_cases h : i = j
    · subst i; simp [pin]
    simp [pin,h]
  rw [he,he]
  exact ho _ _ _ _

end LinearCycles.Law
end
