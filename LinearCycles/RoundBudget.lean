module

public import LinearCycles.CostStep

/-! Telescope the signal and bound the deterministic cost allowance for every phase, including the last one. -/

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
open Filter
variable {N : ℕ} {p σ : ℝ}

def threshold (N : ℕ) := 1/100 + 240*allowance N
def budget (N : ℕ) (p : ℝ) (k : ℕ) (σ : ℝ) := 1/1000 + σ + 46 * (k*p*surcharge N)

def BudgetScale (N : ℕ) :=
  240 * allowance N ≤ 1/1000 ∧ 46 * (22 * log N * surcharge N) ≤ 1/1000

theorem budget_scale : ∀ᶠ N in atTop, BudgetScale N := by
  filter_upwards [Sampling.scale_compare 240000 (by norm_num : -(3:ℝ)/1000 < 0),
    log_compare 1012000 (by norm_num) (by norm_num : -(8:ℝ)/10000 < 0)] with N he ht
  rw [rpow_zero] at he ht
  unfold BudgetScale allowance surcharge
  constructor <;> linarith only [he,ht]

theorem budget_bound (hn : BudgetScale N) (hc : Clock N p) (hk : goal N/2 ≤ phase N p k)
    (hs : σ ≤ threshold N) : budget N p k σ ≤ 15/1000 := by
  have hu := mul_le_mul_of_nonneg_right (hc.duration hk)
    (by unfold surcharge; positivity : 0 ≤ surcharge N)
  unfold threshold at hs
  unfold budget
  linarith only [hu,hs,hn.1,hn.2]

theorem budget_zero (N : ℕ) (p : ℝ) : budget N p 0 0 = 1/1000 := by simp [budget]

theorem threshold_nn (N : ℕ) : 0 ≤ threshold N := by unfold threshold allowance; positivity

theorem Ready.budget_step (hr : F.Ready) (hk : F.GoodCuts cuts) (hs : SignalScale F.N F.d)
    (ht : F.Thin) (hx : F.P.mass x ≠ 0) (hp : F.Passed cuts x) (hi : i ∈ F.s.waiting)
    (hb : (F.old i).net.total ≤ budget F.N F.p k (F.σ i)) :
    F.estimate i (cuts i) x + F.signalCost cuts i x ≤
      budget F.N F.p (k+1) (F.nextWeak cuts x i) := by
  refine (hr.cost_step hk hs ht hx hp hi).trans ?_
  unfold budget at hb ⊢
  rw [Nat.cast_add,Nat.cast_one,nextWeak,premiumCost]
  linarith only [hb]

end RoundData

end LinearCycles.ListChoice
end
