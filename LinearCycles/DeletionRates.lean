module

public import LinearCycles.DeletionNetwork

/-! Lower bounds for individual interactions when two lists share a site, a strong root or a distant pair. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Limits
open Scheme Lists
variable {D : Lists I V Ω} {S : Scheme V} {L : Limits I V} {q t : Item Ω}
    {W W' P P' : Item Ω → ℝ} {Γ Γ' Y Y' : I → ℝ} {i j : I} {v z : V}
    {B : Board V} {x : Proposals Ω} {s : State I V Ω}
    {ρ₀ ρ₁ : ℝ} {c : Item Ω ⊕ Item Ω}
    {k₀ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
    {E : Finset (Item Ω)} {h : ℝ}

section
omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]
theorem local_nn (L : Limits I V) (D : Lists I V Ω) (i : I) (q t : Item Ω) :
    0 ≤ L.localRate D i q t := by
  refine sum_nonneg fun v _ => ?_
  have := L.positive i v
  split <;> positivity

theorem distant_nn (S : Scheme V) (D : Lists I V Ω) (v : V) (q t : Item Ω) :
    0 ≤ distantRate S D v q t := by
  refine sum_nonneg fun z _ => ?_
  split <;> positivity

theorem strong_nn (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (v : V) (q t : Item Ω) :
    0 ≤ L.strongRate S D v q t := by
  unfold strongRate
  split
  · refine add_nonneg ?_ (distant_nn _ _ _ _ _)
    unfold trialRate
    split <;> positivity
  exact le_rfl

theorem global_nn (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (q t : Item Ω) :
    0 ≤ L.globalRate S D q t := sum_nonneg fun _ _ => L.strong_nn _ _ _ _ _

theorem coefficient_nn (L : Limits I V) (S : Scheme V) (D : Lists I V Ω)
    (i : I) (q : Item Ω) (c : Item Ω ⊕ Item Ω) : 0 ≤ L.coefficient S D i q c := by
  cases c with
  | inl t => exact L.local_nn D i q t
  | inr t => exact L.global_nn S D q t

theorem local_le (L : Limits I V) (i : I) (hq : v ∈ D.foot q) (ht : v ∈ D.foot t) :
    2 / L.cap i v ≤ L.localRate D i q t := by
  unfold localRate
  refine le_trans ?_ (single_le_sum (fun z _ => ?_) hq)
  · simp [ht]
  have := L.positive i z
  split <;> positivity

theorem root_le (L : Limits I V) (S : Scheme V) (hq : rooted D (v,v) q)
    (ht : rooted D (v,v) t) : trialRate L.size (2*L.power) ≤ L.globalRate S D q t := by
  refine le_trans ?_ (single_le_sum (f := fun v => L.strongRate S D v q t)
    (fun _ _ => L.strong_nn _ _ _ _ _) hq.2.1)
  simp only [strongRate,show D.strong q.1 v from hq.1,ht,↓reduceIte]
  exact le_add_of_nonneg_right (distant_nn _ _ _ _ _)

theorem far_le (L : Limits I V) (hd : S.horizon < S.metric.dist v z)
    (hq : rooted D (v,z) q) (ht : rooted D (v,z) t) :
    exp (100*S.horizon) ≤ L.globalRate S D q t := by
  refine le_trans ?_ (single_le_sum (f := fun v => L.strongRate S D v q t)
    (fun _ _ => L.strong_nn _ _ _ _ _) hq.2.1)
  rw [strongRate,ite_eq_left (show D.strong q.1 v from hq.1)]
  refine le_add_of_nonneg_of_le (by unfold trialRate; split <;> positivity) ?_
  unfold distantRate
  refine le_trans ?_ (single_le_sum (fun z _ => ?_) hq.2.2)
  · simp [ht,hd]
  split <;> positivity

end

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem rate_le (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (i : I) (q : Item Ω)
    (c : Item Ω ⊕ Item Ω) (Γ : I → ℝ) (P W : Item Ω → ℝ) (hρ : 0 ≤ ρ₀) :
    L.coefficient S D i q c ≤ (L.charges S D Γ ρ₀ P W i).rate q c :=
  le_mul_of_one_le_right (L.coefficient_nn _ _ _ _ _)
    (one_le_exp_iff.mpr (mul_nonneg hρ (S.interaction_nn _ _ _ _)))

end Limits

end LinearCycles.ListChoice
end
