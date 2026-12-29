module

public import LinearCycles.RoundLinks
public import LinearCycles.PriceQuadratic

/-! Use the two statistic moments and the multiplier second moment to control the error in one test after reweighting. -/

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

def part (F : RoundData I V Ω) (a : V × V) := max (F.S.score F.D F.B F.s.item a) 0
def increment (F : RoundData I V Ω) (a : V × V) (x : Proposals Ω) :=
  2 * F.part a * F.X a x + (F.X a x)^2

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem rate_budget (F : RoundData I V Ω) (n : ℕ) : 0 ≤ F.p * trialRate F.N n :=
  mul_nonneg F.trial.pos.le (by unfold trialRate; positivity)

namespace Ready
variable (hr : F.Ready)
include hr

theorem score_mix (q : Item Ω) (ha : F.S.valid a) :
    F.P.mean (fun x => F.row true q x * F.X a x) ≤ 2 * (F.p * trialRate F.N 210) := by
  have hn := hr.round.charge.pos
  have hl := hr.round.charge.four
  have hp := F.trial.pos
  refine Charges.mixed_mean (u := (F.N:ℝ)^300) (by positivity) (hr.first a ha) ?_ ?_
  · have hh : F.P.mean (fun x => (F.row true q x - 1)^2) ≤ F.p * (F.N:ℝ)^3 := by
      refine (hr.round.toSmooth.second (F.S.sub_full _ q)).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.size hp.le)
        (by positivity : 0 ≤ (F.N:ℝ)^2)).trans_eq ?_
      ring
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
    rw [mul_assoc,← one_div,← trialRate]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 20))
        (by unfold trialRate; positivity)) (rate_gap hl (by decide : 210+3+3 ≤ 300))
  refine (mul_le_mul_of_nonneg_left (hr.second a ha) (by positivity)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  exact le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 20))
      (by unfold trialRate; positivity)) (rate_gap hl (by decide : 210+300+3 ≤ 1900))

theorem part_le (hq : 0 < F.s.item q) (ha : a ∈ F.S.tests F.D q) : F.part a ≤ 1 :=
  max_le (hr.affordable.score_lt hq (mem_tests.mp ha)).le zero_le_one

theorem increment_mean (hq : 0 < F.s.item q) (ha : a ∈ F.S.tests F.D q) :
    F.P.mean (fun x => F.row true q x * F.increment a x) ≤ 7 * (F.p * trialRate F.N 210) := by
  have hv := (mem_tests.mp ha).1
  exact Charges.excess_mean (le_max_right _ _) (hr.part_le hq ha) (F.rate_budget _)
    (fun x => (hr.row_bounds true q x).2) ((hr.second a hv).trans
      (mul_le_mul_of_nonneg_left (rate_anti F.L.large (by decide : 210 ≤ 1900)) F.trial.pos.le))
    (hr.score_mix q hv)

theorem increment_total (hq : 0 < F.s.item q) :
    (∑ a ∈ F.S.tests F.D q, F.P.mean (fun x => F.row true q x * F.increment a x)) ≤
      F.p * trialRate F.N 100 := by
  refine (sum_le_sum fun a ha => hr.increment_mean hq ha).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hp := F.trial.pos
  have ht := mul_le_mul_of_nonneg_left (rate_gap hr.round.charge.four
    (by decide : 100+4+3 ≤ 210)) hp.le
  refine (mul_le_mul_of_nonneg_right (Scheme.count hr.round.short F.S q)
    (mul_nonneg (by norm_num) (F.rate_budget _))).trans ?_
  linarith only [ht,mul_nonneg (pow_nonneg (Nat.cast_nonneg F.N) 4) (F.rate_budget 210)]

end Ready
end RoundData

end LinearCycles.ListChoice
end
