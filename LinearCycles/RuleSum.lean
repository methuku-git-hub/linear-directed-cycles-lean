module

public import LinearCycles.ResidualLoad

/-! Combine several finite families of nonnegative constraints. Every family inherits the unit capacity, while the expected incidence adds exactly. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable {ι : Type} {Ω : ι → Type} {x : ∀ i, Ω i} {A : Finset J}
  {read : Finset J → Finset ι} {r₀ : ℕ}

structure Rules (J : Type) {ι : Type} (Ω : ι → Type) where
  Id : Type
  [finite : Fintype Id]
  uses : Id → Finset J
  fee : Id → (∀ i, Ω i) → ℝ
  nn : ∀ i x, 0 ≤ fee i x

attribute [instance] Rules.finite
namespace Rules
variable (D E : Rules J Ω)

def rank (k : ℕ) := ∀ i, (D.uses i).card ≤ k

def reads (read : Finset J → Finset ι) := ∀ i, Depends (read (D.uses i)) (D.fee i)

def obeys (x : ∀ i, Ω i) (A : Finset J) := limited D.uses (fun i => D.fee i x) A

def plus : Rules J Ω where
  Id := D.Id ⊕ E.Id
  uses := Sum.elim D.uses E.uses
  fee := Sum.elim D.fee E.fee
  nn := by rintro (i|i); exact D.nn i; exact E.nn i

theorem plus_rank (h : D.rank k) (g : E.rank k) : (D.plus E).rank k := by
  rintro (i|i)
  · exact h i
  exact g i

theorem plus_reads (h : D.reads read) (g : E.reads read) : (D.plus E).reads read := by
  rintro (i|i)
  · exact h i
  exact g i

def spent (x : ∀ i, Ω i) (A : Finset J) (j : J) :=
  ∑ i with j ∈ D.uses i ∧ D.uses i ⊆ A, D.fee i x

theorem spent_nn (x : ∀ i, Ω i) (A : Finset J) (j : J) : 0 ≤ D.spent x A j :=
  sum_nonneg fun _ _ => D.nn _ _

theorem plus_spent (x : ∀ i, Ω i) (A : Finset J) (j : J) :
    (D.plus E).spent x A j = D.spent x A j + E.spent x A j := by
  simp only [spent,sum_filter]
  rw [show (∑ i : (D.plus E).Id, if j ∈ (D.plus E).uses i ∧ (D.plus E).uses i ⊆ A then
    (D.plus E).fee i x else 0) = _ from Fintype.sum_sum_type
      (fun i : D.Id ⊕ E.Id => if j ∈ Sum.elim D.uses E.uses i ∧ Sum.elim D.uses E.uses i ⊆ A then
        Sum.elim D.fee E.fee i x else 0)]
  rfl

theorem separate (h : (D.plus E).obeys x A) : D.obeys x A ∧ E.obeys x A := by
  have hs (j : J) (hj : j ∈ A) : D.spent x A j + E.spent x A j ≤ 1 :=
    (D.plus_spent E x A j).symm.trans_le (h j hj)
  exact ⟨fun j hj => (le_add_of_nonneg_right (E.spent_nn x A j)).trans (hs j hj),
    fun j hj => (le_add_of_nonneg_left (D.spent_nn x A j)).trans (hs j hj)⟩

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] (P : ∀ i, Law (Ω i))

def expected (j : J) := through D.uses (fun i => (independent P).mean (D.fee i)) j

theorem plus_expected (j : J) : (D.plus E).expected P j = D.expected P j + E.expected P j := by
  simp only [expected,through,sum_filter]
  exact Fintype.sum_sum_type (fun i : D.Id ⊕ E.Id => if j ∈ Sum.elim D.uses E.uses i then
    (independent P).mean (Sum.elim D.fee E.fee i) else 0)

end Rules

end LinearCycles.Allocation
end
