module

public import LinearCycles.CenteredTail

/-! The effect of a site vector is the sum of its entries on proposals, counted once per proposal. Adding the mean preserves linearity in the vector. -/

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

def point (v z : V) : ℝ := if z = v then 1 else 0

def offerValue (D : Lists I V Ω) (B : V → ℝ) (i : I) (a : Option (Ω i)) :=
  ∑ v ∈ D.offered i a, B v

def impact (D : Lists I V Ω) (B : V → ℝ) (x : Proposals Ω) :=
  ∑ v, B v * D.visitsAt v x

def tally (D : Lists I V Ω) (P : Law (Proposals Ω)) (B : V → ℝ) (x : Proposals Ω) :=
  D.impact B x + P.mean (D.impact B)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] [Fintype V] in
theorem point_nn (v z : V) : 0 ≤ point v z := by unfold point; split <;> norm_num

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] [Fintype V] in
theorem offerValue_nn (hb : ∀ v, 0 ≤ B v) (D : Lists I V Ω) (i : I) (a : Option (Ω i)) :
    0 ≤ D.offerValue B i a := sum_nonneg fun _ _ => hb _

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem impact_nn (hb : ∀ v, 0 ≤ B v) (D : Lists I V Ω) (x : Proposals Ω) :
    0 ≤ D.impact B x := sum_nonneg fun _ _ => mul_nonneg (hb _) (D.visitsAt_nn _ _)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem impact_eq (D : Lists I V Ω) (B : V → ℝ) (x : Proposals Ω) :
    D.impact B x = ∑ i, D.offerValue B i (x i) := by
  simp only [impact,visitsAt,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [offerValue,seen,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem impact_point (D : Lists I V Ω) (v : V) (x : Proposals Ω) :
    D.impact (point v) x = D.visitsAt v x := by
  simp [impact,point]

theorem tally_nn (hb : ∀ v, 0 ≤ B v) (D : Lists I V Ω) (P : Law (Proposals Ω))
    (x : Proposals Ω) : 0 ≤ D.tally P B x :=
  add_nonneg (impact_nn hb D x) (P.ge_zero (impact_nn hb D))

theorem tally_point (D : Lists I V Ω) (P : Law (Proposals Ω)) (v : V) (x : Proposals Ω) :
    D.visitsAt v x ≤ D.tally P (point v) x := by
  rw [tally,impact_point]
  exact le_add_of_nonneg_right (P.ge_zero (impact_nn (point_nn _) D))

theorem tally_add (D : Lists I V Ω) (P : Law (Proposals Ω)) (B C : V → ℝ) (x : Proposals Ω) :
    D.tally P (fun v => B v + C v) x = D.tally P B x + D.tally P C x := by
  unfold tally impact
  simp only [add_mul,sum_add_distrib,Law.plus]
  ring

theorem tally_mul (D : Lists I V Ω) (P : Law (Proposals Ω)) (c : ℝ) (B : V → ℝ)
    (x : Proposals Ω) : D.tally P (fun v => c * B v) x = c * D.tally P B x := by
  unfold tally impact
  simp only [mul_assoc,← Finset.mul_sum,Law.scale,mul_add]

theorem tally_sum (D : Lists I V Ω) (P : Law (Proposals Ω)) (E : Finset A) (F : A → V → ℝ)
    (x : Proposals Ω) :
    D.tally P (fun v => ∑ j ∈ E, F j v) x = ∑ j ∈ E, D.tally P (F j) x := by
  have hh (y) : D.impact (fun v => ∑ j ∈ E, F j v) y = ∑ j ∈ E, D.impact (F j) y := by
    simp only [impact,Finset.sum_mul]
    exact sum_comm
  unfold tally
  rw [show D.impact (fun v => ∑ j ∈ E, F j v) = _ from funext hh,Law.sum,sum_add_distrib]

end Lists

end LinearCycles.ListChoice
end
