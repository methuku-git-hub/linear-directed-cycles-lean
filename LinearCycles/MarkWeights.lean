module

public import LinearCycles.GuardSlots
public import LinearCycles.GuardCharge

/-! Weights for all marked versions of one list. The comparison after a full experiment is the input comparison for the next, including a common deletion or rescaling. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

variable {A B : Finset (I × V)} {a c : I} {v : V} {m : I × V} {z : ν}
variable {J : ℕ → ι} {x : ∀ i, Ω i}
variable {c₀ : ℝ} {Q : Slots I V} {E : Experiment P V ρ δ N}

structure Prices (Q : Slots I V) (D : ℕ) (c : ℝ) where
  value : Finset (I × V) → ℝ
  nonneg : ∀ A, 0 ≤ value A
  factor : 0 ≤ c
  support : ∀ A, 0 < value A → Q.valid D A
  compare : ∀ A a, a ∈ Q.tested D A → value A ≤ c * value (insert (a,Q.label a) A)

namespace Prices

def initial (Q : Slots I V) (D : ℕ) {w : ℝ} (hw : 0 ≤ w) : Prices Q D 1 where
  value A := if Q.valid D A then w else 0
  nonneg _ := by split <;> [exact hw; exact le_rfl]
  factor := zero_le_one
  support := by intro A ha; split at ha <;> [assumption; exact False.elim (lt_irrefl _ ha)]
  compare := by
    intro A a ha
    rw [one_mul]
    by_cases h : Q.valid D A
    · rw [ite_eq_left h,ite_eq_left (Q.extend h ha)]
    rw [ite_eq_right h]
    split <;> [exact hw; exact le_rfl]

variable (W : Prices Q D c₀) (E : Experiment P V ρ δ N)
    (hk : Q.bounded D K)

def adjusted (W : Prices Q D c₀) (E : Experiment P V ρ δ N)
    (S : Finset ι) (x : ∀ i, Ω i) (A : Finset (I × V)) :=
  weight P (E.hit (Q.sites D A)) (W.value A) S x

omit [DecidableEq ι] in
theorem adjusted_nn (S : Finset ι) (x : ∀ i, Ω i) (A : Finset (I × V)) :
    0 ≤ W.adjusted E S x A := weight_nonneg _ _ _ _ _ (W.nonneg _)

omit [DecidableEq ι] in
theorem adjusted_valid (S : Finset ι) (x : ∀ i, Ω i) (A : Finset (I × V))
    (h : 0 < W.adjusted E S x A) : Q.valid D A := by
  apply W.support
  by_contra! he
  have hu := le_antisymm he (W.nonneg A)
  simp [adjusted,weight,hu] at h

include hk in
theorem adjusted_compare (S : Finset ι) (x : ∀ i, Ω i) (ha : a ∈ Q.tested D A) :
    W.adjusted E S x A ≤ c₀ * exp (2*(K:ℝ)*ρ) * W.adjusted E S x (insert (a,Q.label a) A) := by
  let m := (a,Q.label a)
  refine (E.window (Q.cover D A m) (card_image_le.trans (hk _))
    (Q.fewer (subset_insert _ _) D) (W.nonneg A) S x).trans ?_
  unfold adjusted weight
  have hp := prod_nonneg (s := S) fun i _ =>
    factor_nonneg P (E.hit (Q.sites D (insert m A))) i (x i)
  have hh := mul_le_mul_of_nonneg_right (W.compare A a ha)
    (mul_nonneg (exp_pos (2*(K:ℝ)*ρ)).le hp)
  unfold m at *
  linarith only [hh]

def pass (W : Prices Q D c₀) (E : Experiment P V ρ δ N) (hk : Q.bounded D K) (x : ∀ i, Ω i) {b : ℝ} (hb : 0 ≤ b) :
    Prices Q D (c₀ * exp (2*(K:ℝ)*ρ)) where
  value A := b * W.adjusted E univ x A
  nonneg A := mul_nonneg hb (W.adjusted_nn _ _ _ _)
  factor := mul_nonneg W.factor (exp_pos _).le
  support := by
    intro A ha
    exact W.adjusted_valid _ _ _ _ (pos_of_mul_pos_right ha hb)
  compare := by
    intro A a ha
    rw [mul_left_comm (c₀ * _)]
    exact mul_le_mul_of_nonneg_left (W.adjusted_compare E hk _ _ ha) hb

end Prices

end LinearCycles.Guards
end
