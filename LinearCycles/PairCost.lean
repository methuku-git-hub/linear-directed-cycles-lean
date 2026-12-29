module

public import LinearCycles.NormalizerFloor

/-! Expand the contribution of a shared proposal as a sum indexed by two sites. The kernel may count both visits or restrict the types of visits. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {x : Proposals Ω} {P : Law (Proposals Ω)}
    {Λ : ∀ i, Law (Option (Ω i))} {i : I} {q : Item Ω} {v : V}
    {B C : V → ℝ} {θ u : ℝ} {A : Type} {E : Finset A} {R U : Retained V}
variable [Fintype V]
variable {K K' : V → V → ℝ} {F G : ∀ i, Option (Ω i) → V → ℝ}

def pairCost (K : V → V → ℝ) (B C : V → ℝ) :=
  ∑ v, ∑ z, B v * C z * K v z

def pairKernel (Λ : ∀ i, Law (Option (Ω i))) (F G : ∀ i, Option (Ω i) → V → ℝ) (v z : V) :=
  ∑ i, (Λ i).mean fun a => F i a v * G i a z

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem pairCost_mono (hb : ∀ v, 0 ≤ B v) (hc : ∀ v, 0 ≤ C v)
    (hk : ∀ v z, K v z ≤ K' v z) :
    pairCost K B C ≤ pairCost K' B C :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (hk _ _) (mul_nonneg (hb _) (hc _))

theorem pairCost_add (K K' : V → V → ℝ) (B C : V → ℝ) :
    pairCost (fun v z => K v z + K' v z) B C = pairCost K B C + pairCost K' B C := by
  simp only [pairCost,mul_add,sum_add_distrib]

theorem pairCost_limit (hb : ∀ v, 0 ≤ B v) (hc : ∀ v, 0 ≤ C v)
    (hk : ∀ v z, B v ≠ 0 → C z ≠ 0 → K v z ≤ u) :
    pairCost K B C ≤ (∑ v, B v) * (∑ z, C z) * u := by
  rw [Finset.sum_mul,Finset.sum_mul]
  refine sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun z _ => ?_
  by_cases hv : B v = 0
  · simp [hv]
  by_cases hz : C z = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (hk v z hv hz) (mul_nonneg (hb _) (hc _))

theorem pairCost_sum (K : V → V → ℝ) (C : V → ℝ) (E : Finset A) (f : A → V → ℝ) :
    pairCost K (fun v => ∑ j ∈ E, f j v) C = ∑ j ∈ E, pairCost K (f j) C := by
  simp only [pairCost,Finset.sum_mul]
  rw [sum_comm (s := E)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem pairCost_sum_right (K : V → V → ℝ) (B : V → ℝ) (E : Finset A) (f : A → V → ℝ) :
    pairCost K B (fun z => ∑ j ∈ E, f j z) = ∑ j ∈ E, pairCost K B (f j) := by
  simp only [pairCost,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm (s := E)]
  exact sum_congr rfl fun _ _ => sum_comm

end Lists
namespace Lists
variable [Fintype V]

omit [DecidableEq I] in
theorem pairCost_kernel (Λ : ∀ i, Law (Option (Ω i))) (F G : ∀ i, Option (Ω i) → V → ℝ)
    (B C : V → ℝ) :
    pairCost (pairKernel Λ F G) B C =
      ∑ i, (Λ i).mean (fun a => (∑ v, B v * F i a v) * ∑ z, C z * G i a z) := by
  unfold pairCost pairKernel
  simp only [Finset.mul_sum (s := (univ : Finset I)),← Law.scale]
  simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset I))]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [← Law.sum (Λ i) univ (fun a z => B _ * C z * (F i a _ * G i a z))]
  rw [← Law.sum (Λ i) univ (fun a v => ∑ z, B v * C z * (F i a v * G i a z))]
  refine Law.congr _ fun a _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun z _ => by ring

end Lists

end LinearCycles.ListChoice
end
