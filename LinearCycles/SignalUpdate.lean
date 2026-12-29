module

public import LinearCycles.DifferenceCost

/-! The centered correction at every family. A signal that has crossed its threshold stays fixed, even if that family waits another round. -/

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

def GoodCuts (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)) :=
  ∀ i, (F.old i).net.Proper (cuts i)

def frozen (F : RoundData I V Ω) (i : I) := 1/100 ≤ F.σ i

def shift (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)) (i : I)
    (x : Proposals Ω) :=
  if i ∈ F.s.waiting ∧ ¬ F.frozen i then
    F.difference i (cuts i) x - F.P.mean (F.difference i (cuts i))
  else 0

def nextWeak (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (x : Proposals Ω) (i : I) := F.σ i + F.shift cuts i x

theorem centered (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)) (i : I) :
    F.P.mean (F.shift cuts i) = 0 := by
  by_cases he : i ∈ F.s.waiting ∧ ¬ F.frozen i
  · unfold shift
    simp only [ite_eq_left he,Law.minus,Law.mean_const,sub_self]
  unfold shift
  simp only [he,↓reduceIte,Law.mean_const]

namespace Ready
variable (hr : F.Ready)
include hr

theorem choose : ∃ cuts, F.GoodCuts cuts := by
  choose c hc using fun i => (hr.valid i).net.proper
  exact ⟨c,hc⟩

theorem slope_nn : 0 ≤ signalSlope F.N F.d := by
  have := log_nonneg hr.endScale.one
  unfold signalSlope
  positivity

theorem frozen_offers (hi : F.frozen i) (hx : F.P.mass x ≠ 0)
    (j : I) (hv : v ∈ F.D.offered j (x j)) : ¬ F.D.weakHit i j v := by
  have hh := F.trial.atom hx j
  cases ht : x j with
  | none => rw [ht,no_offer] at hv; exact (notMem_empty _ hv).elim
  | some a =>
    rw [ht] at hh hv
    have hp : 0 < F.s.item ⟨j,a⟩ := (eligible_pos.mp (F.trial.support hh).2).1
    have hy : 1 ≤ F.Y i := one_le_exp_iff.mpr (mul_nonneg hr.slope_nn (sub_nonneg.mpr hi))
    exact fun he => hr.enforced.protected hr.fixed.signal hy hp ⟨v,hv,he⟩

theorem frozen_exposure (hi : F.frozen i) (hx : F.P.mass x ≠ 0) :
    F.D.exposure F.T i x = 0 := by
  exact sum_eq_zero fun j _ => sum_eq_zero fun v hv => ite_eq_right (hr.frozen_offers hi hx j hv)

theorem frozen_difference (hk : F.GoodCuts cuts) (hi : i ∈ F.s.waiting) (hf : F.frozen i)
    (hx : F.P.mass x ≠ 0) : F.difference i (cuts i) x = 0 := by
  have he := hr.diff_bound hi (hk i) x
  have hu : F.maximum i x ≤ 0 := (min_le_left _ _).trans_eq (hr.frozen_exposure hf hx)
  exact abs_nonpos_iff.mp (by linarith only [he,hu])

theorem shift_eq (hk : F.GoodCuts cuts) (hi : i ∈ F.s.waiting) (hx : F.P.mass x ≠ 0) :
    F.shift cuts i x = F.difference i (cuts i) x - F.P.mean (F.difference i (cuts i)) := by
  rw [shift]
  split
  · rfl
  next h =>
    have hf : F.frozen i := by tauto
    rw [hr.frozen_difference hk hi hf hx,
      F.P.congr (fun y hy => hr.frozen_difference hk hi hf hy),Law.mean_const,sub_zero]

theorem estimate_eq (hk : F.GoodCuts cuts) (hi : i ∈ F.s.waiting) (hx : F.P.mass x ≠ 0) :
    F.estimate i (cuts i) x =
      F.value i (cuts i) false x - F.P.mean (F.value i (cuts i) false) +
      F.P.mean (F.estimate i (cuts i)) + F.shift cuts i x := by
  rw [hr.shift_eq hk hi hx]
  unfold difference
  rw [Law.minus]
  ring

end Ready
end RoundData

end LinearCycles.ListChoice
end
