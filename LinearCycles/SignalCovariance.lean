module

public import LinearCycles.SignalMoments

/-! Control the mixed term of the signal price by the exposure product. The tally contains its own deterministic mean term, so centering costs only a constant factor. -/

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

def tally (F : RoundData I V Ω) (q : Item Ω) :=
  F.D.tally F.P (F.S.listVector F.D F.B F.s.item q)

namespace Ready
variable (hr : F.Ready)
include hr

theorem hard_deviation (q : Item Ω) (x : Proposals Ω) :
    |F.row false q x - 1| ≤ 9 * F.tally q x := by
  have hh := (hr.round.toPrepared.dominates q).tally_error (hr.round.toPrepared.full_floor q)
    (hr.round.toPrepared.list_nn q) (show (0:ℝ) ≤ 1 ∧ (1:ℝ) ≤ 1 from ⟨zero_le_one,le_rfl⟩) x
  simpa only [row,change,Bool.false_eq_true,↓reduceIte,Retained.relative,Retained.mixed,
    sub_self,zero_mul,one_mul,zero_add,Retained.hardRate,tally] using hh

theorem tally_nn (q : Item Ω) (x : Proposals Ω) : 0 ≤ F.tally q x :=
  Lists.tally_nn (hr.round.toPrepared.list_nn q) F.D F.P x

theorem tally_mean (q : Item Ω) (x : Proposals Ω) : F.P.mean (F.tally q) ≤ 2 * F.tally q x :=
  mean_pointwise (hr.round.toPrepared.list_nn q) F.D F.P x

variable (hk : F.GoodCuts cuts)
include hk

theorem tally_diff (hi : i ∈ F.s.waiting) (q : Item Ω) :
    F.P.mean (fun x => F.tally q x * |F.difference i (cuts i) x|) ≤
      60 * (F.p * hitRate F.N) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hr.round.toSmooth.exposure_product hr.round.area hr.round.few q i) (by norm_num))
  rw [← Law.scale]
  refine F.P.mono fun x => ?_
  rw [mul_left_comm 60]
  exact mul_le_mul_of_nonneg_left ((hr.diff_bound hi (hk i) x).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))) (hr.tally_nn q x)

theorem tally_shift (q : Item Ω) (i : I) :
    F.P.mean (fun x => F.tally q x * |F.shift cuts i x|) ≤
      180 * (F.p * hitRate F.N) := by
  by_cases he : i ∈ F.s.waiting ∧ ¬ F.frozen i
  · let g := F.difference i (cuts i)
    have hh : F.P.mean (F.tally q) * |F.P.mean g| ≤
        2 * F.P.mean (fun x => F.tally q x * |g x|) := by
      refine (mul_le_mul_of_nonneg_left (abs_average F.P (g := fun x => |g x|)
        (fun _ => le_rfl) (f := g)) (F.P.ge_zero (hr.tally_nn q))).trans ?_
      rw [← Law.scale,← Law.scale]
      exact F.P.mono fun x => (mul_le_mul_of_nonneg_right
        (hr.tally_mean q x) (abs_nonneg (g x))).trans_eq (by ring)
    have hu := F.P.mono (fun x => mul_le_mul_of_nonneg_left
      (abs_sub (g x) (F.P.mean g)) (hr.tally_nn q x))
    simp only [mul_add,Law.plus,Law.scale_right] at hu
    simp only [shift,ite_eq_left he]
    change F.P.mean (fun x => F.tally q x * |g x-F.P.mean g|) ≤ _
    have hl : F.P.mean (fun x => F.tally q x * |g x|) ≤ 60*(F.p*hitRate F.N) :=
      hr.tally_diff hk he.1 q
    linarith only [hu,hh,hl]
  simp only [shift,ite_eq_right he,abs_zero,mul_zero,Law.mean_const]
  exact mul_nonneg (by norm_num) (mul_nonneg F.trial.pos.le (hitRate_nn _))

theorem covariance (q : Item Ω) (i : I) :
    |F.P.mean (fun x => F.row false q x * F.shift cuts i x)| ≤
      1620 * (F.p * hitRate F.N) := by
  have ht := abs_average F.P (f := fun x => (F.row false q x - 1) * F.shift cuts i x)
    (g := fun x => 9*F.tally q x * |F.shift cuts i x|) (fun x => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hr.hard_deviation q x) (abs_nonneg _))
  simp only [sub_mul,one_mul,Law.minus,centered,sub_zero,mul_assoc,Law.scale] at ht
  linarith only [ht,hr.tally_shift hk q i]

end Ready
end RoundData

end LinearCycles.ListChoice
end
