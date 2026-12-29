module

public import LinearCycles.SelectionDuration
public import LinearCycles.ManyHits

/-! The contact matrix uses the original end sets and pins. A positive large charge requires a visit to one of its defining sites. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v : V} {N : ℕ}
variable {s t : State I V Ω}
variable {p : ℝ}
variable [Fintype V] {T : I → V → ℝ} {l : I} {a : Option (Ω l)} {δ : ℝ}
variable {η : ℝ} {F : ∀ i, Option (Ω i) → Prop}
    {x : ∀ i, Option (Ω i)} {C : Finset I}
variable {τ : I → ℝ} {f : ∀ i, Ω i} (ht : D.Pins T N)
variable {y M : ℝ}

def rate (D : Lists I V Ω) (T : I → V → ℝ) (δ : ℝ) (l i : I) :=
  3 * ∑ v with D.high T δ i l v, T l v

def future (D : Lists I V Ω) (T : I → V → ℝ) (δ y : ℝ) (τ : I → ℝ) (l : I) :=
  ∑ i, D.rate T δ l i * exp (y*(τ i-1/200))

def chance (D : Lists I V Ω) (T : I → V → ℝ) (δ y : ℝ) (τ : I → ℝ) (l : I) :=
  min 1 (D.future T δ y τ l)

def premium (D : Lists I V Ω) (T : I → V → ℝ) (δ y M : ℝ) (τ : I → ℝ) (l : I) :=
  1 + M * D.chance T δ y τ l

namespace Pins
include ht

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem rate_nn (δ : ℝ) (l i : I) : 0 ≤ D.rate T δ l i :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ht.nn _ _)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem future_nn (δ y : ℝ) (τ : I → ℝ) (l : I) :
    0 ≤ D.future T δ y τ l := sum_nonneg fun _ _ => mul_nonneg (ht.rate_nn _ _ _) (exp_pos _).le

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem chance_range (δ y : ℝ) (τ : I → ℝ) (l : I) :
    0 ≤ D.chance T δ y τ l ∧ D.chance T δ y τ l ≤ 1 :=
  ⟨le_min zero_le_one (ht.future_nn δ y τ l),min_le_left _ _⟩

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem premium_range (δ y : ℝ) (hm : 0 ≤ M) (τ : I → ℝ) (l : I) :
    1 ≤ D.premium T δ y M τ l ∧ D.premium T δ y M τ l ≤ 1 + M := by
  have he := ht.chance_range δ y τ l
  exact ⟨le_add_of_nonneg_right (mul_nonneg hm he.1),add_le_add le_rfl (mul_le_of_le_one_right hm he.2)⟩

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem rate_prod (δ : ℝ) (l i : I) :
    δ * D.rate T δ l i ≤ 3 * ∑ v, T l v * T i v := by
  rw [rate,mul_left_comm,Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans (b := ∑ v with D.high T δ i l v, T l v * T i v)
    (sum_le_sum fun v hv => ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => mul_nonneg (ht.nn _ _) (ht.nn _ _))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (mem_filter.mp hv).2.2.2 (ht.nn l v)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem rate_row (δ : ℝ) (l : I) :
    δ * (∑ i, D.rate T δ l i) ≤ 3 * (endCount N * pinCap N) := by
  rw [Finset.mul_sum]
  refine (sum_le_sum fun i _ => ht.rate_prod δ l i).trans ?_
  rw [← Finset.mul_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht.row l) (by unfold pinCap; positivity))
  rw [Finset.sum_mul]
  exact sum_le_sum fun v _ => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ht.column v) (ht.nn l v)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem rate_col (δ : ℝ) (i : I) :
    δ * (∑ l, D.rate T δ l i) ≤ 3 * (endCount N * pinCap N) := by
  rw [Finset.mul_sum]
  refine (sum_le_sum fun l _ => ht.rate_prod δ l i).trans ?_
  rw [← Finset.mul_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ht.row i) (by unfold pinCap; positivity))
  rw [Finset.sum_mul]
  exact sum_le_sum fun v _ => by
    rw [← Finset.sum_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (ht.column v) (ht.nn i v)

end Pins
end Lists

end LinearCycles.ListChoice
end
