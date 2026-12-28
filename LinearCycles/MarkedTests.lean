module

public import LinearCycles.MarkWeights

/-! One collection of terms with a common mark scale. Observables can have different coordinate supports, and the tested slots and witness omissions can depend on the term. -/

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
variable {S : Finset ι} {r : Finset ν} {w : ℝ}

structure Collection (E : Experiment P V ρ δ N) (I ν : Type) (D K : ℕ) (c₀ M : ℝ) where
  slots : ν → Slots I V
  weights : ∀ z, Prices (slots z) D c₀
  observable : ν → (∀ i, Ω i) → ℝ
  coords : ν → Finset ι
  localize : ∀ z, Depends (coords z) (observable z)
  nonneg : ∀ z x, 0 ≤ observable z x
  domain : Finset I
  inside : ∀ z, (slots z).active ⊆ domain
  windows : ∀ z, (slots z).bounded D K
  width : 1 ≤ D
  positive : 0 < M
  charge : c₀ * exp (2*(K:ℝ)*ρ) ≤ 2

namespace Collection
variable (F : Collection E I ν D K c₀ M)

def tests (A : Finset (I × V)) : Law.Tests P ν where
  H z := E.hit ((F.slots z).sites D A)
  w z := M^A.card * (F.weights z).value A
  f := F.observable
  I := F.coords
  support := F.localize
  positive z := mul_nonneg (pow_nonneg F.positive.le _) ((F.weights z).nonneg _)
  observable := F.nonneg
  hit _ := E.safe _

omit [DecidableEq ι] in
theorem cost (A : Finset (I × V)) (z : ν) (S : Finset ι) :
    ∑ i ∈ S, q P ((F.tests A).H z) i ≤ F.domain.card * ρ := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => q_nonneg _ _ _).trans ?_
  exact (E.budget _).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (((F.slots z).sites_size D A).trans (card_le_card (F.inside z)))) E.positive)

omit [DecidableEq ι] in
theorem price_step (ha : a ∈ (F.slots z).tested D A) :
    M * (F.tests A).w z ≤ c₀ * (F.tests (insert (a,(F.slots z).label a) A)).w z := by
  have he := (F.weights z).compare A a ha
  simp only [tests,card_insert_of_notMem ((F.slots z).new_mark F.width ha),pow_succ]
  exact (show M * (M ^ A.card * (F.weights z).value A) =
    M ^ A.card * M * (F.weights z).value A by ring).trans_le
    ((mul_le_mul_of_nonneg_left he (mul_nonneg (pow_nonneg F.positive.le _) F.positive.le)).trans_eq
      (by ring))

theorem step (J : ℕ → ι) (j : ℕ) (x : ∀ i, Ω i) (ha : a ∈ (F.slots z).tested D A) :
    M * (F.tests A).term J z j x ≤
      2 * (F.tests (insert (a,(F.slots z).label a) A)).term J z j x := by
  let m := (a,(F.slots z).label a)
  let Q := F.slots z
  refine le_trans ?_ (mul_le_mul_of_nonneg_right F.charge
    ((F.tests (insert m A)).nonneg J z j x))
  exact E.compare (Q.cover D A m) (card_image_le.trans (F.windows z _))
    (Q.fewer (subset_insert _ _) D) ((F.tests A).positive z) (F.nonneg z)
    F.positive.le (F.price_step ha) (past J j) x

end Collection

end LinearCycles.Guards
end
