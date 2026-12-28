module

public import LinearCycles.Predecessor
public import LinearCycles.CountMoment

/-! Compare a predicted failure probability with an observed failure by a positive exponential test. Both inputs may already include a weight in the unit interval. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

open Intervals
variable {A : Type} [Fintype A] {P Q : Law A} {G H : ℕ → A → ℝ}
    {T : ℕ} {S : Finset ℕ} {D : ℝ}

theorem test_point {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    exp (x/4-y) ≤ 1 + (x-y)/2 := by
  have h₁ : exp (x/4) ≤ 1+x/2 := by
    rw [show x/4=x/2/2 by ring]
    exact half_exp (by linarith) (by linarith)
  have h₂ : exp (-y) ≤ 1-y/2 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp y) (by linarith : 0 ≤ 1-y/2)
    nlinarith
  rw [sub_eq_add_neg,exp_add]
  exact (mul_le_mul h₁ h₂ (exp_pos _).le (by linarith)).trans
    (by nlinarith [mul_nonneg hx.1 hy.1])

def Later (G H : ℕ → A → ℝ) (S : Finset ℕ) (T i : ℕ) (f : A → ℝ) :=
  ∀ x y, (∀ j ∈ S, i+T ≤ j → G j x = G j y ∧ H j x = H j y) → f x = f y

structure ReverseComparison (Q : Law A) (G H : ℕ → A → ℝ) (S : Finset ℕ) (T : ℕ) : Prop where
  predicted : ∀ i ∈ S, ∀ x, 0 ≤ G i x ∧ G i x ≤ 1
  actual : ∀ i ∈ S, ∀ x, 0 ≤ H i x ∧ H i x ≤ 1
  compare : ∀ i ∈ S, ∀ f : A → ℝ, (∀ x, 0 ≤ f x) → Later G H S T i f →
    Q.mean (fun x => G i x * f x) ≤ Q.mean (fun x => H i x * f x)

variable (h : ReverseComparison Q G H S T)
include h

theorem ReverseComparison.step (hi : i ∈ S) (f : A → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hf : Later G H S T i f) :
    Q.mean (fun x => exp (G i x/4-H i x)*f x) ≤ Q.mean f := by
  have hx := Q.mono fun x =>
    mul_le_mul_of_nonneg_right (test_point (h.predicted i hi x) (h.actual i hi x)) (hn x)
  refine hx.trans ?_
  simp only [add_mul,one_mul,div_mul_eq_mul_div,sub_mul]
  simp only [div_eq_mul_inv,Q.plus,Q.minus,Q.scale_right]
  linarith [h.compare i hi f hn hf]

end LinearCycles.Cuts
end
