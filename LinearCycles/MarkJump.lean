module

public import LinearCycles.MarkedTests

/-! Uniform hit mass and joint jump from the next-level tests. The number of potential new marks is bounded by the number of positions times the maximum size of one reservation. -/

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
namespace Collection
variable [Fintype ν] (F : Collection E I ν D K c₀ M)

def capped (A : Finset (I × V)) (J : ℕ → ι) (j : ℕ) (x : ∀ i, Ω i) (U : ℝ) :=
  ∀ m : I × V, (F.tests (insert m A)).total J j x ≤ U

def hitPrice (U : ℝ) := 2 * ((F.domain.card:ℝ)*N)*U/M

theorem mark_mass (h : F.capped A J j x U) (hu : 0 ≤ U)
    (r : Finset ν) (a : Ω (J j)) :
    (F.tests A).hitMass J j x r a ≤ F.hitPrice U := by
  let S := F.domain ×ˢ E.reserve (J j) a
  let H := fun m z => (F.tests (insert m A)).term J z j x
  have h0 (m) (_ : m ∈ S) (z) (_ : z ∈ r) : 0 ≤ H m z :=
    (F.tests _).nonneg J z j x
  have hA (m) (_ : m ∈ S) : ∑ z ∈ r, H m z ≤ U :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ r)
      fun z _ _ => (F.tests _).nonneg J z j x).trans (h m)
  have he (z) (_ : z ∈ r) (hh : (F.tests A).H z (J j) a) :
      ∃ m ∈ S, M * (F.tests A).term J z j x ≤ 2 * H m z := by
    obtain ⟨v,hv,hr⟩ := hh
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact ⟨_,mem_product.mpr ⟨F.inside z (mem_filter.mp hb).1,hr⟩,F.step J j x hb⟩
  refine ((F.tests A).bound_by_marks J j x r a S H M U F.positive h0 hA he).trans ?_
  have hs : S.card ≤ F.domain.card*N := by
    unfold S
    rw [card_product]
    exact Nat.mul_le_mul_left _ (E.size _ _)
  have hn : (S.card:ℝ) ≤ F.domain.card*(N:ℝ) := by exact_mod_cast hs
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by norm_num)) hu) F.positive.le

theorem outside (h : F.capped A J j x U) (hu : 0 ≤ U)
    (hs : ∀ z ∈ r, J j ∉ F.coords z) (hj : J j ∉ past J j) (a : Ω (J j)) :
    ∑ z ∈ r, |(F.tests A).term J z (j+1) (Function.update x (J j) a) -
      (F.tests A).term J z j x| ≤ 3 * F.hitPrice U :=
  (F.tests A).outside_jump J j x r hs (fun _ _ => E.half _ _) hj (F.mark_mass h hu r) a

end Collection

end LinearCycles.Guards
end
