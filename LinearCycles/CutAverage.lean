module

public import LinearCycles.CutCharges
public import LinearCycles.CutDeletion
public import LinearCycles.Law

/-! Apply multipliers to each copy of a list and discount each interaction. Average the cost on a fixed cut. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

namespace Charges
variable {R C : Type} [Fintype R] [Fintype C] {D E : Charges R C} {k : Cut R C}
    {r : R} {c : C} {w : R → ℝ} {b : C → ℝ} {η : ℝ}
variable {X : Type} [Fintype X] {P : Law X} {a u v : ℝ}
  {f F : R → X → ℝ} {g G : C → X → ℝ} {z : R → C → ℝ} {d e : R → X → ℝ} {x y : X}

def moved (D : Charges R C) (f : R → X → ℝ) (g : C → X → ℝ)
    (z : R → C → ℝ) (d : R → X → ℝ) (x : X) : Capacity R C where
  row r := D.row r * f r x
  direct r := D.row r * d r x
  link r c := D.net.link r c * (z r c * (f r x * g c x))
  column c := D.net.column c * g c x

structure Average (D : Charges R C) (k : Cut R C) (P : Law X) (a u : ℝ)
    (f : R → X → ℝ) (g : C → X → ℝ) (z : R → C → ℝ) (d : R → X → ℝ) : Prop where
  row : ∀ r, P.mean (f r) ≤ a
  col : ∀ c, P.mean (g c) ≤ a
  link : ∀ r c, P.mean (fun x => z r c * (f r x * g c x)) ≤ a
  direct : ∀ r ∈ k.rows, P.mean (d r) ≤ D.price r * a + u
  error : 0 ≤ u

namespace Average
variable (ha : D.Average k P a u f g z d) (hd : D.Valid)
include ha hd

omit [Fintype R] [Fintype C] in
theorem at_row (r : R) :
    P.mean (fun x => (D.moved f g z d x).rowCost k r) ≤ D.net.rowCost k r * a + D.row r * u := by
  by_cases hr : r ∈ k.rows
  · simp only [Capacity.rowCost,hr,↓reduceIte,Capacity.kept,moved,Law.plus,Law.scale,Law.sum]
    have he := mul_le_mul_of_nonneg_left (ha.direct r hr) (hd.row r)
    have hh := sum_le_sum (s := k.cols) fun c _ =>
      mul_le_mul_of_nonneg_left (ha.link r c) (hd.net.2.2.1 r c)
    simp only [Law.scale,← Finset.sum_mul] at hh
    change _ ≤ (D.row r * D.price r + _) * a + _
    linarith only [he,hh]
  simp only [Capacity.rowCost,hr,↓reduceIte,moved,Law.scale]
  exact (mul_le_mul_of_nonneg_left (ha.row r) (hd.row r)).trans
    (le_add_of_nonneg_right (mul_nonneg (hd.row r) ha.error))

omit [Fintype R] [Fintype C] in
theorem column (c : C) :
    P.mean (fun x => (D.moved f g z d x).colCost k c) ≤ D.net.colCost k c * a := by
  by_cases hc : c ∈ k.cols
  · simp [Capacity.colCost,hc]
  simp only [Capacity.colCost,hc,↓reduceIte,moved,Law.scale]
  exact mul_le_mul_of_nonneg_left (ha.col c) (hd.net.2.2.2 c)

theorem cost :
    P.mean (fun x => (D.moved f g z d x).cost k) ≤ D.net.cost k * a + D.net.mass * u := by
  simp only [Capacity.cost,Law.plus,Law.sum]
  refine (add_le_add (sum_le_sum (fun r _ => ha.at_row hd r))
    (sum_le_sum (fun c _ => ha.column hd c))).trans_eq ?_
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul]
  simp only [Capacity.mass,net]
  ring

end Average
end Charges

end LinearCycles.ListChoice
end
