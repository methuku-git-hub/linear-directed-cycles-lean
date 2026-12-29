module

public import LinearCycles.ValueVariation

/-! An explicit pointwise bound for the effect of weak hits on both copies of the cost. The global column multipliers are identical in the two evaluations. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace RoundData
open Lists Scheme Limits
variable [Fintype V] {F : RoundData I V Ω} {q t : Item Ω}
    {c : Item Ω ⊕ Item Ω} {R U : Retained V} {i j l : I} {a : V × V}
    {x y : Proposals Ω} {v z : V} {w u : ℝ} {b : Bool}
    {κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}

def effect (F : RoundData I V Ω) (x : Proposals Ω) (q : Item Ω) : ℝ :=
  if F.sensitive q x then 3 else 0

namespace Ready
variable (hr : F.Ready)
include hr

theorem effect_mass (i : I) (x : Proposals Ω) :
    (∑ q, family F.s.item i q * F.effect x q) ≤ 3 * F.maximum i x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr.sensitive_mass i x) (by norm_num))
  rw [Finset.mul_sum]
  exact sum_le_sum fun q _ => by unfold effect; split <;> simp [mul_comm]

theorem local_effect (hk : (F.old i).net.Proper κ) (x : Proposals Ω) :
    (∑ c, (F.old i).net.altCol κ c * (6 * c.elim (F.effect x) (fun _ => 0))) ≤
      18 * F.maximum i x := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,add_zero]
  refine le_trans (b := 6 * ∑ q, family F.s.item i q * F.effect x q) ?_ ?_
  · rw [Finset.mul_sum]
    refine sum_le_sum fun q _ => ?_
    have hh : (F.old i).net.altCol κ (.inl q) ≤ 1 * family F.s.item i q :=
      Charges.alt_le hk.1 _
    rw [one_mul] at hh
    rw [mul_left_comm 6]
    exact mul_le_mul_of_nonneg_right hh (by unfold effect; split <;> norm_num)
  linarith only [hr.effect_mass i x]

theorem value_difference (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ) (x : Proposals Ω) :
    |F.value i κ true x - F.value i κ false x| ≤ 54 * F.maximum i x := by
  refine (hr.value_change (r := F.effect x) (e := fun _ => 0)
    (g := fun c => c.elim (F.effect x) (fun _ => 0)) hi hk
    (fun _ _ h => hr.difference_rate h x) (fun _ => by simp) ?_).trans ?_
  · intro c
    cases c with
    | inl q =>
      simp only [col,boost,Sum.elim_inl,mul_one]
      exact hr.difference_rate (F.S.sub_full _ q) x
    | inr t => simp only [col,Sum.elim_inr,sub_self,abs_zero,le_refl]
  refine (add_le_add le_rfl (hr.local_effect hk x)).trans ?_
  simp only [mul_zero,add_zero]
  have hh : (∑ q, family F.s.item i q * (12 * F.effect x q)) ≤ 36 * F.maximum i x := by
    simp only [mul_left_comm (family F.s.item i _) 12,← Finset.mul_sum]
    linarith only [hr.effect_mass i x]
  linarith only [hh]

theorem fees_bound (i : I) (x : Proposals Ω) :
    0 ≤ F.fees i x ∧ F.fees i x ≤ 4 * F.maximum i x := by
  have hh := hr.maximum_nn i x
  have hu := F.D.mix_range F.T F.N i x
  have ht : 0 ≤ allowance F.N := by unfold allowance; positivity
  have he : allowance F.N * F.D.mixing F.T F.N i x ≤ F.maximum i x := by
    by_cases hi : F.D.exposure F.T i x ≤ allowance F.N
    · rw [no_mix hr.round.charge.pos hi,mul_zero]
      exact hh
    exact (mul_le_of_le_one_right ht hu.2).trans (le_min (le_of_not_ge hi) (by linarith only [ht]))
  have hc := mul_le_of_le_one_left hh (rpow_le_one_of_one_le_of_nonpos F.L.large
    (by norm_num : -(2:ℝ)/1000 ≤ 0))
  unfold fees
  exact ⟨add_nonneg (mul_nonneg (by positivity) hu.1) (by positivity),by linarith only [he,hc]⟩

theorem diff_bound (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ) (x : Proposals Ω) :
    |F.difference i κ x| ≤ 60 * F.maximum i x := by
  rw [difference,estimate,add_sub_right_comm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (hr.fees_bound i x).1]
  linarith only [hr.value_difference hi hk x,(hr.fees_bound i x).2,hr.maximum_nn i x]

end Ready
end RoundData

end LinearCycles.ListChoice
end
