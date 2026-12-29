module

public import LinearCycles.ProposalProduct

/-! First and mixed second moments of the effect of site vectors on independent proposals. -/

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

theorem mean_impact (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) (B : V → ℝ) :
    (independent Λ).mean (D.impact B) = ∑ i, (Λ i).mean (D.offerValue B i) := by
  rw [funext (D.impact_eq B),sum_mean]

theorem impact_bound (hb : ∀ v, 0 ≤ B v) (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ) :
    (independent Λ).mean (D.impact B) ≤ θ * ∑ v, B v := by
  unfold impact
  rw [Law.sum,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [Law.scale,D.mean_visit,mul_comm θ]
  exact mul_le_mul_of_nonneg_left (hl v) (hb v)

theorem mean_tally (D : Lists I V Ω) (P : Law (Proposals Ω)) (B : V → ℝ) :
    P.mean (D.tally P B) = 2 * P.mean (D.impact B) := by
  unfold tally
  rw [Law.plus,Law.mean_const,two_mul]

theorem mean_pointwise (hb : ∀ v, 0 ≤ B v) (D : Lists I V Ω) (P : Law (Proposals Ω))
    (x : Proposals Ω) : P.mean (D.tally P B) ≤ 2 * D.tally P B x := by
  rw [mean_tally,tally]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (impact_nn hb D x)) (by norm_num)

theorem tally_expectation (hb : ∀ v, 0 ≤ B v) (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ) :
    (independent Λ).mean (D.tally (independent Λ) B) ≤ 2*θ * ∑ v, B v := by
  rw [mean_tally,mul_assoc]
  exact mul_le_mul_of_nonneg_left (impact_bound hb hl) (by norm_num)

theorem impact_product (hb : ∀ v, 0 ≤ B v) (hc : ∀ v, 0 ≤ C v)
    (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) :
    (independent Λ).mean (fun x => D.impact B x * D.impact C x) ≤
      (∑ i, (Λ i).mean (fun a => D.offerValue B i a * D.offerValue C i a)) +
        (independent Λ).mean (D.impact B) * (independent Λ).mean (D.impact C) := by
  simp only [D.mean_impact,D.impact_eq]
  exact cross_sum Λ (offerValue_nn hb D) (offerValue_nn hc D)

theorem tally_product (hb : ∀ v, 0 ≤ B v) (hc : ∀ v, 0 ≤ C v)
    (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) :
    (independent Λ).mean (fun x => D.tally (independent Λ) B x * D.tally (independent Λ) C x) ≤
      (∑ i, (Λ i).mean (fun a => D.offerValue B i a * D.offerValue C i a)) +
        4 * (independent Λ).mean (D.impact B) * (independent Λ).mean (D.impact C) := by
  unfold tally
  rw [cross_plus_mean]
  linarith only [impact_product hb hc D Λ]

end Lists

end LinearCycles.ListChoice
end
