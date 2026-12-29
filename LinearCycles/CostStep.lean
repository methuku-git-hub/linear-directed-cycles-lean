module

public import LinearCycles.SignalMean
public import LinearCycles.GoodProposals

/-! On simultaneous success of the two cost tests, the entire random increase beyond the deterministic allowance is a signal increment. -/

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

def Passed (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (x : Proposals Ω) :=
  ∀ i ∈ F.s.waiting,
    costPass F.trial.law F.N F.p (F.value i (cuts i) false) x ∧
    costPass F.trial.law F.N F.p (F.signalCost cuts i) x

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem precision_le (F : RoundData I V Ω) : precision F.N F.p ≤ F.premiumCost := by
  rw [precision,← mul_one_div]
  exact F.tiny (by decide)

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem pin_charge (F : RoundData I V Ω) : F.p * pinCap F.N ≤ F.premiumCost :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le F.L.large
    (by norm_num : -(1:ℝ)/1000 ≤ -8/10000)) F.trial.pos.le

theorem Ready.cost_step (hr : F.Ready) (hk : F.GoodCuts cuts) (hs : SignalScale F.N F.d)
    (ht : F.Thin) (hx : F.P.mass x ≠ 0) (hp : F.Passed cuts x) (hi : i ∈ F.s.waiting) :
    F.estimate i (cuts i) x + F.signalCost cuts i x ≤
      (F.old i).net.total + F.shift cuts i x + 46 * F.premiumCost := by
  obtain ⟨ha,hb⟩ := hp i hi
  change F.value i (cuts i) false x ≤ F.P.mean (F.value i (cuts i) false) + precision F.N F.p at ha
  change F.signalCost cuts i x ≤ F.P.mean (F.signalCost cuts i) + precision F.N F.p at hb
  rw [hr.estimate_eq hk hi hx]
  linarith only [ha,hb,hr.estimate_mean ht hi (hk i),hr.signal_mean hk hs hi,
    F.precision_le,F.pin_charge]

end RoundData

end LinearCycles.ListChoice
end
