module

public import LinearCycles.ChargeCycle

/-! Summing over ordered pairs of turns. A test containing an arc
can contain it on either side of the pair. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tests
open Finset Real DirectedCycles Tour
open scoped Classical

variable {V : Type} [Fintype V] {R : Bool → Finset (Arc V)}
open Allocation Kernel Law
variable {X : Digraph V} {r : ℕ} {W : Kernel V} {Z : Finset V}
  {Ω : Arc V → Type}

def inc (e : Arc V) (f : Turn V → ℝ) := ∑ q with e ∈ ends q, f q

def productCost (b : ℝ) (H : Turn V → V → ℝ) (q z : Turn V) :=
  b * ∑ v, H q v * H z v

variable {b : ℝ} {H : Turn V → V → ℝ}

theorem prod_nonneg (hb : 0 ≤ b) (hH : ∀ q v, 0 ≤ H q v) (q z : Turn V) :
    0 ≤ productCost b H q z :=
  mul_nonneg hb (sum_nonneg fun _ _ => mul_nonneg (hH _ _) (hH _ _))

theorem one_side (e : Arc V) (b : ℝ) (H : Turn V → V → ℝ) :
    (∑ q, ∑ z, if e ∈ ends q then productCost b H q z else 0) =
      b * ∑ v, inc e (fun q => H q v) * (∑ z, H z v) := by
  simp_rw [← ite_sum_zero,← sum_filter,productCost,← Finset.mul_sum]
  congr 1
  simp_rw [inc,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]

theorem through_sum (e : Arc V) (f : TestId V → ℝ) {a : ℝ} {A : Turn V → ℝ}
    (ha : 0 ≤ a) (hA : ∀ q, 0 ≤ A q) (hb : 0 ≤ b) (hH : ∀ q v, 0 ≤ H q v)
    (hs : ∀ q, f (.inl q) ≤ a * A q)
    (hp : ∀ q z, f (.inr (q,z)) ≤ productCost b H q z) :
    through (extent X r) f e ≤ a * inc e A +
      2*b * ∑ v, inc e (fun q => H q v) * (∑ z, H z v) := by
  rw [through,sum_filter,Fintype.sum_sum_type]
  apply add_le_add
  · rw [inc,Finset.mul_sum,sum_filter]
    refine sum_le_sum fun q _ => ?_
    by_cases he : e ∈ ends q
    · rw [ite_eq_left he]
      split
      · exact hs q
      exact mul_nonneg ha (hA q)
    unfold extent
    split <;> simp [vars,he]
  rw [Fintype.sum_prod_type,mul_assoc,← one_side e b H,two_mul]
  conv_rhs =>
    rhs
    rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hsym : productCost b H z q = productCost b H q z := by
    exact congrArg (b * ·) (sum_congr rfl (fun v _ => mul_comm (H z v) (H q v)))
  rw [hsym]
  have h₀ := prod_nonneg hb hH q z
  have h₁ := hp q z
  by_cases he : e ∈ ends q
  · rw [ite_eq_left he]
    split <;> split <;> linarith
  by_cases he' : e ∈ ends z
  · rw [ite_eq_left he',ite_eq_right he]
    split <;> linarith
  unfold extent
  split <;> simp [vars,he,he']

theorem sum_cap (e : Arc V) {M : ℝ} (hH : ∀ q v, 0 ≤ H q v)
    (h : ∀ v, (∑ z, H z v) ≤ M) :
    (∑ v, inc e (fun q => H q v) * (∑ z, H z v)) ≤
      inc e (fun q => ∑ v, H q v) * M := by
  rw [inc,sum_comm,Finset.sum_mul]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v)
    (sum_nonneg fun q _ => hH q v)

end LinearCycles.Tests
end
