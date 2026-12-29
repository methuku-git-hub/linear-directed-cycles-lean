module

public import LinearCycles.VectorMeans

/-! A maximum on a single proposal and a bound on the total mass give the second moment. Centering an input of size one sixth of the tally costs at most half the tally. -/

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

def commonImpact (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) (B C : V → ℝ) :=
  ∑ i, (Λ i).mean (fun a => D.offerValue B i a * D.offerValue C i a)

omit [Fintype V] [DecidableEq I] in
theorem common_symm (D : Lists I V Ω) (Λ : ∀ i, Law (Option (Ω i))) (B C : V → ℝ) :
    D.commonImpact Λ B C = D.commonImpact Λ C B := by
  exact sum_congr rfl fun i _ => (Λ i).congr fun a _ => mul_comm _ _

theorem common_le (hb : ∀ i a, D.offerValue B i a ≤ u) (hc : ∀ v, 0 ≤ C v)
    (Λ : ∀ i, Law (Option (Ω i))) :
    D.commonImpact Λ B C ≤ u * (independent Λ).mean (D.impact C) := by
  rw [D.mean_impact,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Law.scale]
  exact Law.mono _ fun a => mul_le_mul_of_nonneg_right (hb _ _) (offerValue_nn hc D _ _)

theorem tally_square_aux (hb : ∀ v, 0 ≤ B v) (hu : 0 ≤ u)
    (hv : ∀ i a, D.offerValue B i a ≤ u) (hm : (independent Λ).mean (D.impact B) ≤ μ) :
    (independent Λ).mean (fun x => (D.tally (independent Λ) B x)^2) ≤ u*μ + 4*μ^2 := by
  have hc := (common_le hv hb Λ).trans (mul_le_mul_of_nonneg_left hm hu)
  have hs := pow_le_pow_left₀ ((independent Λ).ge_zero (impact_nn hb D)) hm 2
  simp only [sq]
  refine (tally_product hb hb D Λ).trans ?_
  exact add_le_add hc (by linarith only [hs])

theorem tally_square (hb : ∀ v, 0 ≤ B v) (hu : 0 ≤ u) (ht : 0 ≤ θ)
    (hv : ∀ i a, D.offerValue B i a ≤ u) (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ)
    (hm : ∑ v, B v ≤ μ) :
    (independent Λ).mean (fun x => (D.tally (independent Λ) B x)^2) ≤
      u*θ*μ + 4*θ^2*μ^2 := by
  refine (tally_square_aux hb hu hv
    ((impact_bound hb hl).trans (mul_le_mul_of_nonneg_left hm ht))).trans_eq ?_
  ring

theorem input_square {g : Proposals Ω → ℝ}
    (hg : ∀ x, |g x| ≤ D.tally P B x) :
    P.mean (fun x => (g x)^2) ≤ P.mean (fun x => (D.tally P B x)^2) := by
  refine P.mono fun x => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg x) 2

theorem center_input {g : Proposals Ω → ℝ}
    (hb : ∀ v, 0 ≤ B v) (hg : ∀ x, |g x| ≤ D.tally P B x / 6) (x : Proposals Ω) :
    2 * |P.center g x| ≤ D.tally P B x := by
  have h₁ := P.mono (fun y => (le_abs_self _).trans (hg y))
  have h₂ := P.mono (fun y => (neg_le_abs _).trans (hg y))
  have he : P.mean (fun y => -g y) = -P.mean g := by simp [Law.mean,mul_neg]
  rw [he] at h₂
  have hh : P.mean (fun y => D.tally P B y / 6) = P.mean (D.tally P B) / 6 := by
    simp only [div_eq_mul_inv,Law.scale_right]
  rw [hh] at h₁ h₂
  have hu : |P.mean g| ≤ P.mean (D.tally P B) / 6 := abs_le.mpr ⟨by linarith only [h₂],h₁⟩
  unfold Law.center
  linarith only [hu,abs_sub (g x) (P.mean g),hg x,mean_pointwise hb D P x]

end Lists

end LinearCycles.ListChoice
end
