module

public import LinearCycles.RoundEstimates

/-! A directed network with row and column vertices. A cut records the rows on the source side and the columns on the sink side. Those are the vertices whose interactions are charged. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

structure Capacity (R C : Type) where
  row : R → ℝ
  direct : R → ℝ
  link : R → C → ℝ
  column : C → ℝ

structure Cut (R C : Type) where
  rows : Finset R
  cols : Finset C
  deriving Fintype

namespace Capacity
variable {R C : Type} [Fintype R] [Fintype C] {D E : Capacity R C} {k : Cut R C}
    {r : R} {c : C}

def Nonnegative (D : Capacity R C) :=
  (∀ r, 0 ≤ D.row r) ∧ (∀ r, 0 ≤ D.direct r) ∧ (∀ r c, 0 ≤ D.link r c) ∧
    (∀ c, 0 ≤ D.column c)

def kept (D : Capacity R C) (k : Cut R C) (r : R) :=
  D.direct r + ∑ c ∈ k.cols, D.link r c

def rowCost (D : Capacity R C) (k : Cut R C) (r : R) :=
  if r ∈ k.rows then D.kept k r else D.row r

def colCost (D : Capacity R C) (k : Cut R C) (c : C) :=
  if c ∈ k.cols then 0 else D.column c

def cost (D : Capacity R C) (k : Cut R C) :=
  (∑ r, D.rowCost k r) + ∑ c, D.colCost k c

def Minimizes (D : Capacity R C) (k : Cut R C) : Prop := ∀ t, D.cost k ≤ D.cost t

theorem exists_min (D : Capacity R C) : ∃ k, D.Minimizes k := by
  obtain ⟨k,_,hk⟩ := exists_min_image univ D.cost
    ⟨(⟨∅,∅⟩ : Cut R C),mem_univ _⟩
  exact ⟨k,fun t => hk t (mem_univ _)⟩

def best (D : Capacity R C) := (exists_min D).choose

def minimum (D : Capacity R C) := D.cost D.best

theorem best_min (D : Capacity R C) : D.Minimizes D.best := (exists_min D).choose_spec

theorem min_le (D : Capacity R C) (k : Cut R C) : D.minimum ≤ D.cost k := D.best_min k

theorem Minimizes.value (hk : D.Minimizes k) : D.cost k = D.minimum :=
  le_antisymm (hk _) (D.min_le k)

omit [Fintype R] [Fintype C] in
theorem Nonnegative.kept (h : D.Nonnegative) (k : Cut R C) (r : R) : 0 ≤ D.kept k r :=
  add_nonneg (h.2.1 r) (sum_nonneg fun c _ => h.2.2.1 r c)

theorem Nonnegative.cost (h : D.Nonnegative) (k : Cut R C) : 0 ≤ D.cost k := by
  refine add_nonneg (sum_nonneg fun r _ => ?_) (sum_nonneg fun c _ => ?_)
  · unfold rowCost
    split <;> [exact h.kept _ _;exact h.1 _]
  unfold colCost
  split <;> [exact le_rfl;exact h.2.2.2 _]

theorem Nonnegative.minimum (h : D.Nonnegative) : 0 ≤ D.minimum := h.cost _

theorem expanded (D : Capacity R C) (k : Cut R C) :
    D.cost k =
      (∑ r, if r ∈ k.rows then D.direct r else D.row r) +
      (∑ r ∈ k.rows, ∑ c ∈ k.cols, D.link r c) + ∑ c, D.colCost k c := by
  rw [cost,← show univ.filter (· ∈ k.rows) = k.rows by ext; simp]
  simp only [mem_filter,mem_univ,true_and,sum_filter,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun r _ => by unfold rowCost kept; split_ifs <;> simp

end Capacity

end LinearCycles.ListChoice
end
