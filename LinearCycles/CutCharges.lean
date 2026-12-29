module

public import LinearCycles.CutDeletion

/-! Write the cut capacities as products of weights and rates. Weight and price decreases will yield pointwise bounds on all four capacities. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

structure Charges (R C : Type) where
  row : R → ℝ
  price : R → ℝ
  col : C → ℝ
  fee : C → ℝ
  rate : R → C → ℝ

namespace Charges
variable {R C : Type} [Fintype R] [Fintype C] {D E : Charges R C} {k : Cut R C}
    {r : R} {c : C} {w : R → ℝ} {b : C → ℝ} {η : ℝ}

def net (D : Charges R C) : Capacity R C where
  row := D.row
  direct := fun r => D.row r * D.price r
  link := fun r c => D.row r * D.col c * D.rate r c
  column := fun c => D.fee c * D.col c

structure Valid (D : Charges R C) : Prop where
  row : ∀ r, 0 ≤ D.row r
  price : ∀ r, 0 ≤ D.price r
  col : ∀ c, 0 ≤ D.col c
  fee : ∀ c, 0 ≤ D.fee c
  rate : ∀ r c, 0 ≤ D.rate r c

structure Reduced (D E : Charges R C) : Prop where
  old : D.Valid
  new : E.Valid
  row : ∀ r, E.row r ≤ D.row r
  price : ∀ r, E.price r ≤ D.price r
  col : ∀ c, E.col c ≤ D.col c
  fee : E.fee = D.fee
  rate : E.rate = D.rate

def lost (D E : Charges R C) (r : R) := D.row r - E.row r

def priceAt (D : Charges R C) (k : Cut R C) (r : R) :=
  D.price r + ∑ c ∈ k.cols, D.col c * D.rate r c

omit [Fintype R] [Fintype C] in
theorem Valid.net (h : D.Valid) : D.net.Nonnegative :=
  ⟨h.row,fun r => mul_nonneg (h.row r) (h.price r),
    fun r c => mul_nonneg (mul_nonneg (h.row r) (h.col c)) (h.rate r c),
    fun c => mul_nonneg (h.fee c) (h.col c)⟩

omit [Fintype R] [Fintype C] in
theorem kept (D : Charges R C) (k : Cut R C) (r : R) :
    D.net.kept k r = D.row r * D.priceAt k r := by
  simp only [Capacity.kept,net,priceAt,mul_add,Finset.mul_sum,mul_assoc]

theorem retained_price (hk : D.net.Proper k) (hr : r ∈ k.rows) :
    D.priceAt k r ≤ 1 := by
  have hh := hk.1.row_bound hr
  rw [kept] at hh
  refine le_of_mul_le_mul_left ?_ (show 0 < D.row r from hk.2 _ hr)
  rw [mul_one]
  exact hh

theorem price_bound (hd : D.Valid) (hk : D.net.Proper k) (hr : r ∈ k.rows) :
    D.price r ≤ 1 :=
  (le_add_of_nonneg_right (sum_nonneg (s := k.cols) fun c _ =>
    mul_nonneg (hd.col c) (hd.rate r c))).trans (retained_price hk hr)

namespace Reduced
variable (h : D.Reduced E)
include h
omit [Fintype R] [Fintype C]

theorem lost_nn (r : R) : 0 ≤ D.lost E r := sub_nonneg.mpr (h.row r)

omit h in
theorem row_eq (D E : Charges R C) (r : R) : E.net.row r + D.lost E r = D.net.row r := by simp [net,lost]

theorem direct (r : R) :
    E.net.direct r + D.lost E r * D.price r ≤ D.net.direct r := by
  simp only [net,lost]
  linarith only [mul_le_mul_of_nonneg_left (h.price r) (h.new.row r)]

theorem link (r : R) (c : C) :
    E.net.link r c + D.lost E r * D.col c * D.rate r c ≤ D.net.link r c := by
  simp only [net,lost,h.rate]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.col c) (h.new.row r))
    (h.old.rate r c)]

theorem column (c : C) : E.net.column c ≤ D.net.column c := by
  simp only [net,h.fee]
  exact mul_le_mul_of_nonneg_left (h.col c) (h.old.fee c)

end Reduced
end Charges

end LinearCycles.ListChoice
end
