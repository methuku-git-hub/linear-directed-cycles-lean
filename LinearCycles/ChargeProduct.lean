module

public import LinearCycles.ProximityCharge

/-! Separate a sum of proposal charges into shared-proposal and independent contributions. The same estimate will handle an activation bit. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v z : V} {N : ℕ}
    {s : State I V Ω} {T : I → V → ℝ} {p : ℝ} {Λ : ∀ i, Law (Option (Ω i))}
    {x : Proposals Ω} {B C : V → ℝ} {θ u : ℝ} {q : Item Ω}
    {P : Law (Proposals Ω)}
variable {F : ∀ i, Option (Ω i) → ℝ} {a : Option (Ω i)} {e : ℝ}

def jointCharge (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i)))
    (F : ∀ i, Option (Ω i) → ℝ) (v : V) :=
  ∑ i, (Λ i).mean (fun a => D.seen v i a * F i a)

omit [Fintype I] [DecidableEq I] in
theorem mean_seen (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) (v : V) (i : I) :
    (Λ i).mean (D.seen v i) = (Λ i).prob (fun a => v ∈ D.offered i a) := by
  refine (Λ i).congr fun a _ => ?_
  by_cases ha : v ∈ D.offered i a <;> simp [seen,ha]

omit [DecidableEq I] in
theorem jointCharge_bound (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ)
    (ht : 0 ≤ u) (hf : ∀ i a, F i a ≤ u) (v : V) :
    D.jointCharge Λ F v ≤ θ * u := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hl v) ht)
  rw [Rejection.labelLoad,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← D.mean_seen Λ,← Law.scale_right]
  exact (Λ i).mono fun a => mul_le_mul_of_nonneg_left (hf i a) (D.seen_nn _ _ _)

variable [Fintype V]

omit [DecidableEq I] in
theorem shared_charge (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i)))
    (F : ∀ i, Option (Ω i) → ℝ) (B : V → ℝ) :
    (∑ i, (Λ i).mean (fun a => D.offerValue B i a * F i a)) =
      ∑ v, B v * D.jointCharge Λ F v := by
  simp only [jointCharge,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun i _ => ?_
  have he (a) : D.offerValue B i a = ∑ v, B v * D.seen v i a := by
    simp only [offerValue,seen,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [he,Finset.sum_mul,Law.sum,mul_assoc,Law.scale]

theorem tally_charge (hb : ∀ v, 0 ≤ B v) (hf : ∀ i a, 0 ≤ F i a)
    (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) :
    (independent Λ).mean (fun x => D.tally (independent Λ) B x * ∑ i, F i (x i)) ≤
      (∑ v, B v * D.jointCharge Λ F v) +
        2 * (independent Λ).mean (D.impact B) * ∑ i, (Λ i).mean (F i) := by
  unfold tally
  rw [cross_one_mean (independent Λ) (D.impact B) (fun x => ∑ i, F i (x i)),
    sum_mean,D.mean_impact,← D.shared_charge]
  simp only [D.impact_eq]
  linarith only [cross_sum Λ (offerValue_nn hb D) hf]

end Lists

end LinearCycles.ListChoice
end
