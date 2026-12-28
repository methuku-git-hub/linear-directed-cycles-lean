module

public import LinearCycles.GroupJump

/-! Exponent arithmetic for a strong root. The individual comparison costs a square root in the root probability. This leaves enough room for the number of sampled partners. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites Pieces Filter
variable {J : ℕ → ι} {x : ∀ i, Ω i} {c₀ : ℝ} {A : Finset (I × V)}
variable {E : Experiment P V ρ δ N} {Z : Type} {z : ν} {F₀ D₂ J₀ r : ℕ}
variable {d : ℕ}

structure Exponents (J₀ d D₂ F₀ : ℕ) : Prop where
  initial : 10^6 ≤ J₀
  first : 10^4*(J₀+1) < d
  second : 10^4*d < D₂
  third : 10^4*(D₂+1) < F₀

def strongCost (N d : ℕ) := 16*cutoff N (d/2)
def turnCost (N d : ℕ) := 8*strongCost N d * (N:ℝ)^110

namespace Exponents
variable (h : Exponents J₀ d D₂ F₀)
include h

theorem limits : 400 ≤ D₂ ∧ d ≤ D₂ ∧ 2*(3*D₂)+241 ≤ F₀ ∧ 2*(10*J₀)+241 ≤ d/3 ∧ d/3 ≤ F₀ := by
  obtain ⟨_,_,_,_⟩ := h
  omega

theorem small_jump (hn : 200 ≤ N) : turnCost N d ≤ cutoff N (d/3)/2 := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have ha := power_pay (k := 110+d/3) (l := d/2-1) hn (by have := h.first; omega)
  have he : (N:ℝ)^(d/2-1)*N = (N:ℝ)^(d/2) := by
    rw [← pow_succ,show d/2-1+1 = d/2 by have := h.first; omega]
  have hh := mul_le_mul ha hu (by norm_num) (by positivity)
  rw [he,pow_add] at hh
  unfold turnCost strongCost cutoff
  field_simp
  linarith only [hh,show 0 ≤ (N:ℝ)^110 * (N:ℝ)^(d/3) by positivity]

theorem price (hn : 1 ≤ (N:ℝ)) :
    13*cutoff N (d/2) + 2*cutoff N (3*D₂) ≤ strongCost N d := by
  have hp : 0 < (N:ℝ) := by linarith
  have hh : cutoff N (3*D₂) ≤ cutoff N (d/2) :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hn (by have := h.second; omega))
  unfold strongCost
  linarith only [hh,show 0 ≤ cutoff N (d/2) by unfold cutoff; positivity]

theorem extra (hn : 1 ≤ (N:ℝ)) :
    cutoff N (10*F₀) ≤ 13*cutoff N (d/2) := by
  have hp : 0 < (N:ℝ) := by linarith
  have he : cutoff N (10*F₀) ≤ cutoff N (d/2) :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hn (by have := h.limits; omega))
  linarith only [he,show 0 ≤ cutoff N (d/2) by unfold cutoff; positivity]

end Exponents

end LinearCycles.Guards
end
