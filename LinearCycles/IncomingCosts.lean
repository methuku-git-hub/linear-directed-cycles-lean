module

public import LinearCycles.AggregateTransfer

/-! Numerical slack when passing the aggregate tests to the second sample. The undivided sum costs at most N to the power 100 times the first sum. -/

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
variable {p : Plan} {T : Z → Type} [∀ k, Fintype (T k)]
  {F : ∀ k, Sites.Family (T k) (Place p) V} {Y₀ : ∀ k, T k → Finset (Place p)}
  {W : ∀ k o, Prices (guardSlots (F k) (Y₀ k) o) (spacing N) c₀}
  {U₀ : Finset (Place p)} {B₀ : Finset (Place p × V)} {k : Z}
variable [Fintype Z] {Z' : Type} [Fintype Z'] {idx : Z' → Z}
variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] {Ω' : ι' → Type} [∀ i, Fintype (Ω' i)]
  {P' : ∀ i, Law (Ω' i)} {ρ' δ' : ℝ} {E' : Experiment P' V ρ' δ' N}
  {J' : ℕ → ι'} {n' : ℕ} {x' : ∀ i, Ω' i}
namespace Stage
variable (s : Stage E p J n F₀ D₂) (s' : Stage E' p J' n' F₀ D₂)
    (H : Events P Z) (H' : Events P' Z')

def secondPrice (N J₀ : ℕ) (M a : ℝ) := 2*(M*(2*a + cutoff N (10*J₀))) + cutoff N (10*J₀)

theorem first_price (hn : 200 ≤ N) (ha : b ≤ (N:ℝ)^4) (J₀ : ℕ) :
    2*b + cutoff N (10*J₀) ≤ 3*(N:ℝ)^4 := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 1 ≤ (N:ℝ) := by linarith
  have hh : cutoff N (10*J₀) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  linarith only [ha,hh,one_le_pow₀ hp (n := 4)]

theorem second_price (hn : 200 ≤ N) (ha : b ≤ (N:ℝ)^4)
    (hm : 0 ≤ M) (hm' : M ≤ (N:ℝ)^100) (J₀ : ℕ) :
    secondPrice N J₀ M b ≤ (N:ℝ)^110/2 := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 1 ≤ (N:ℝ) := by linarith
  have hh : cutoff N (10*J₀) ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  have he := (mul_le_mul_of_nonneg_left (first_price hn ha J₀) hm).trans
    (mul_le_mul_of_nonneg_right hm' (by positivity))
  have hd := power_pay (k := 100+4) (l := 110) hn (by decide)
  have hf := one_le_pow₀ hp (n := 100+4)
  rw [pow_add] at hd hf
  rw [secondPrice]
  linarith only [he,hh,hd,hf]

theorem fits (hn : 200 ≤ N) (ha : ∀ A, average H F₀ W A ≤ (N:ℝ)^4) (J₀ : ℕ) :
    enough H F₀ J₀ W := by
  intro A
  exact (first_price hn (ha A) J₀).trans (by
    linarith only [power_pay (k := 4) (l := 110) hn (by decide),
      show 0 ≤ (N:ℝ)^4 by positivity])

end Stage

end LinearCycles.Guards
end
