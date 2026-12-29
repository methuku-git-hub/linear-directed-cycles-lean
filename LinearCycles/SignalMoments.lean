module

public import LinearCycles.SignalUpdate

/-! The increment is bounded by 240 times the weak threshold. Its second moment is controlled by the product of that threshold and the expected exposure. -/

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
variable {cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)}

theorem abs_average {X : Type} [Fintype X] (P : Law X) {f g : X → ℝ} (h : ∀ x, |f x| ≤ g x) :
    |P.mean f| ≤ P.mean g := by
  rw [abs_le]
  have hh := P.mono (fun x => (abs_le.mp (h x)).1)
  exact ⟨by simpa only [Law.mean,mul_neg,sum_neg_distrib] using hh,P.mono fun x => (abs_le.mp (h x)).2⟩

namespace Ready
variable (hr : F.Ready) (hk : F.GoodCuts cuts)
include hr hk

theorem diff_max (hi : i ∈ F.s.waiting) (x : Proposals Ω) :
    |F.difference i (cuts i) x| ≤ 120 * allowance F.N := by
  have hu : F.maximum i x ≤ 2 * allowance F.N := min_le_right _ _
  linarith only [hr.diff_bound hi (hk i) x,hu]

theorem shift_max (i : I) (x : Proposals Ω) : |F.shift cuts i x| ≤ 240 * allowance F.N := by
  unfold shift
  split
  next he =>
    refine (abs_sub _ _).trans ?_
    linarith only [hr.diff_max hk he.1 x,F.P.abs_mean_le (hr.diff_max hk he.1)]
  rw [abs_zero]
  unfold allowance
  positivity

theorem shift_second (i : I) :
    F.P.mean (fun x => (F.shift cuts i x)^2) ≤ 7200 * allowance F.N * (F.p * endCount F.N) := by
  have hp := F.trial.pos
  have hn : 0 ≤ allowance F.N := by unfold allowance; positivity
  by_cases he : i ∈ F.s.waiting ∧ ¬ F.frozen i
  · simp only [shift,ite_eq_left he]
    refine (best_center _ _ 0).trans ?_
    simp only [sub_zero]
    refine le_trans (b := F.P.mean (fun x => 7200 * allowance F.N * F.maximum i x))
      (F.P.mono fun x => ?_) ?_
    · rw [← sq_abs,sq]
      refine (mul_le_mul (hr.diff_max hk he.1 x) (hr.diff_bound he.1 (hk i) x)
        (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    rw [F.P.scale (7200 * allowance F.N)]
    exact mul_le_mul_of_nonneg_left (hr.maximum_mean i) (by positivity)
  simp only [shift,ite_eq_right he,zero_pow (by decide : 2 ≠ 0),Law.mean_const]
  unfold endCount
  positivity

theorem next_bound (hs : F.σ i ≤ 1/100 + 240 * allowance F.N) (x : Proposals Ω) :
    F.nextWeak cuts x i ≤ 1/100 + 240 * allowance F.N := by
  by_cases hh : F.frozen i
  · simpa [nextWeak,shift,hh] using hs
  have hu : F.σ i < 1/100 := lt_of_not_ge hh
  rw [nextWeak]
  exact add_le_add hu.le (abs_le.mp (hr.shift_max hk i x)).2

end Ready
end RoundData

end LinearCycles.ListChoice
end
