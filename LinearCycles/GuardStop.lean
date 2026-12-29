module

public import LinearCycles.MarkedTransport

/-! If every locally stopped test passes, all versions stay within tolerance through the entire disclosure. The additional-mark comparison needs only the preceding levels of the disclosure history. -/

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

def stable (J : ℕ → ι) (j : ℕ) (x : ∀ i, Ω i) (t : ℝ) :=
  ∀ A : Finset (I × V), |(F.tests A).total J j x - (F.tests A).total J 0 x| ≤ t

theorem stable_cap (h : F.stable J j x t) (hi : ∀ A, (F.tests A).total J 0 x + t ≤ U)
    (A : Finset (I × V)) : F.capped A J j x U := by
  intro m
  have hh := (le_abs_self _).trans (h (insert m A))
  linarith only [hi (insert m A),hh]

theorem all_steps (ht : 0 ≤ t) (hi : ∀ A, (F.tests A).total J 0 x + t ≤ U)
    (hj : ∀ k < n, F.stable J k x t → ∀ A a, (P (J k)).mass a ≠ 0 →
      ∑ z ∈ F.affected (J k), F.change A J k x a z ≤ b)
    (h : ∀ A, ¬ F.failure A J n U b t x) :
    ∀ j ≤ n, F.stable J j x t := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hh A
    cases j with
    | zero => simpa using ht
    | succ j =>
      have he : F.allowed A J U b j x := by
        intro k hk
        have hs := ih k (by omega) (by omega)
        exact ⟨F.stable_cap hs hi A,hj k (by omega) hs A⟩
      exact le_of_not_ge (fun hu => h A ⟨j,hh,he,hu⟩)

theorem individual (ht : 0 ≤ t) (hi : ∀ A, (F.tests A).total J 0 x + t ≤ U)
    (hj : ∀ z, F.coords z = ∅) (h : ∀ A, ¬ F.failure A J n U 0 t x) :
    ∀ j ≤ n, F.stable J j x t :=
  F.all_steps ht hi (fun _ _ _ A a _ => F.no_support hj A J _ x a) h

end Collection

end LinearCycles.Guards
end
