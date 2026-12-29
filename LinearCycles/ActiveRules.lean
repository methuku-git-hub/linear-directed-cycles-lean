module

public import LinearCycles.RuleSum

/-! A constraint that vanishes throughout the support can ignore all coordinates. This keeps incidence and retained capacities unchanged at every outcome of positive probability. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable {ι : Type} {Ω : ι → Type} {x : ∀ i, Ω i} {A : Finset J}
  {read : Finset J → Finset ι} {r₀ : ℕ}
namespace Rules
variable (D E : Rules J Ω)
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] (P : ∀ i, Law (Ω i))

def possible (i : D.Id) :=
  ∃ y, (independent P).mass y ≠ 0 ∧ D.fee i y ≠ 0

def discard : Rules J Ω where
  Id := D.Id
  uses i := if D.possible P i then D.uses i else ∅
  fee i x := if D.possible P i then D.fee i x else 0
  nn i x := by split <;> first | exact D.nn _ _ | exact le_rfl

theorem impossible {i : D.Id} (h : ¬D.possible P i) (hx : (independent P).mass x ≠ 0) :
    D.fee i x = 0 := by
  by_contra he
  exact h ⟨x,hx,he⟩

theorem discard_rank (h : D.rank k) : (D.discard P).rank k := by
  intro i
  change (if D.possible P i then D.uses i else ∅).card ≤ k
  split
  · exact h i
  exact Nat.zero_le k

theorem discard_reads (h : D.reads read) : (D.discard P).reads read := by
  intro i x y he
  change Agree (read (if D.possible P i then D.uses i else ∅)) x y at he
  change (if D.possible P i then D.fee i x else 0) = (if D.possible P i then D.fee i y else 0)
  by_cases hi : D.possible P i
  · rw [ite_eq_left hi] at he
    simp only [ite_eq_left hi]
    exact h i x y he
  simp [hi]

theorem discard_spent (hx : (independent P).mass x ≠ 0) (j : J) :
    (D.discard P).spent x A j = D.spent x A j := by
  simp only [spent,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : D.possible P i
  · simp [discard,h]
  simp [discard,h,D.impossible P h hx]

theorem recover (hx : (independent P).mass x ≠ 0) (h : (D.discard P).obeys x A) : D.obeys x A :=
  fun j hj => (D.discard_spent P hx j).symm.trans_le (h j hj)

theorem discard_expected (j : J) :
    (D.discard P).expected P j = D.expected P j := by
  simp only [expected,through,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : D.possible P i
  · simp [discard,h]
  have hz : (independent P).mean (D.fee i) = 0 :=
    (Law.congr _ (g := fun _ => 0) fun _ hx => D.impossible P h hx).trans (Law.mean_const _ _)
  simp [discard,h,hz]

end Rules

end LinearCycles.Allocation
end
