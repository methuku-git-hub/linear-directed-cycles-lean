module

public import LinearCycles.MarkedTests

/-! At full exposure the charge is the adjusted list weight times the actual observable. With a certain event, this identity holds at every disclosure. -/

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

namespace Collection
variable (F : Collection E I ν D K c₀ M)

omit [DecidableEq ι] in
theorem weight_eq (A : Finset (I × V)) (z : ν) (S : Finset ι) (x : ∀ i, Ω i) :
    weight P ((F.tests A).H z) ((F.tests A).w z) S x =
    M^A.card * (F.weights z).adjusted E S x A := by
  simp only [tests,Prices.adjusted,weight,mul_assoc]

theorem certain (hf : ∀ y, F.observable z y = 1)
    (A : Finset (I × V)) (J : ℕ → ι) (j : ℕ) (x : ∀ i, Ω i) :
    (F.tests A).term J z j x = M^A.card * (F.weights z).adjusted E (past J j) x A := by
  rw [Tests.term,exposure_id _ _ ((F.tests A).hit z),F.weight_eq]
  rw [show (F.tests A).f z = (fun _ => 1) from funext hf,mean_const,mul_one]

theorem actual (hn : past J n = univ) (A : Finset (I × V)) (z : ν) (x : ∀ i, Ω i) :
    (F.tests A).term J z n x = M^A.card * (F.weights z).adjusted E univ x A * F.observable z x := by
  rw [Tests.term,test,hn,reveal_all,F.weight_eq]
  rfl

theorem ordinary (hd : δ ≤ 1/10) (hi : (F.coords z).card ≤ 6)
    (A : Finset (I × V)) (J : ℕ → ι) (j : ℕ) (x : ∀ i, Ω i) :
    (F.tests A).term J z j x ≤ M^A.card * (F.weights z).adjusted E (past J j) x A *
      (2 * (reveal P (past J j) x).mean (F.observable z)) := by
  rw [Tests.term,exposure_id _ _ ((F.tests A).hit z),F.weight_eq]
  exact mul_le_mul_of_nonneg_left
    (six_coordinates P _ ((F.tests A).hit z) _ _ _ (F.localize z) (F.nonneg z)
      hi (fun _ _ => (E.rate _ _).trans hd))
    (mul_nonneg (pow_nonneg F.positive.le _) ((F.weights z).adjusted_nn _ _ _ _))

theorem start (hd : δ ≤ 1/10) (hi : (F.coords z).card ≤ 6)
    (A : Finset (I × V)) (J : ℕ → ι) (x : ∀ i, Ω i) :
    (F.tests A).term J z 0 x ≤ M^A.card * (F.weights z).value A *
      (2 * (independent P).mean (F.observable z)) := by
  have he : freeze P ∅ x = P := by funext i; simp [freeze]
  simpa only [Prices.adjusted,weight,reveal,he,past,range_zero,image_empty,prod_empty,mul_one] using
    F.ordinary hd hi A J 0 x

end Collection

end LinearCycles.Guards
end
