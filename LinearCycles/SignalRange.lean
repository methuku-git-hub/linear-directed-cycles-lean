module

public import LinearCycles.ValueRange

/-! Signals add at most two radii to a change of a cut. The locality bound uses the old prices, so its radius is independent of the round number. -/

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
variable {H : Finset V} {o : Option (Ω j)} {W : Item Ω → ℝ}
variable {B₁ : ℕ}
variable {cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)}
open DirectedCycles
variable {L : Places I V}

namespace Local
variable (hl : F.Local L)
include hl

theorem portion_link (he : F.portion cuts i l ≠ 0) : span L 2 i l := by
  obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero he
  have hf : forbids F.D q l := by
    by_contra hn
    exact right_ne_zero_of_mul hq (ite_eq_right hn)
  obtain ⟨v,hv,_,hs⟩ := hf
  have hh : v ∈ F.D.ends l := Classical.byContradiction fun hn => hs (F.D.covers _ _ hn)
  rw [← family_eq (left_ne_zero_of_mul hq)]
  exact ((hl.placed.sites q.1 q.2 v hv).trans
    (reverse_underlying (hl.placed.ends l v hh))).mono (by omega)

variable (hk : F.GoodCuts cuts)
include hk

theorem shift_link (he : F.shiftCost cuts i j o ≠ 0) : span L 6 i j := by
  by_cases h : F.weakBill i j o = 0
  · refine hl.value_link (hk i) (o := o) ?_
    intro hz
    simp [shiftCost,h,hz] at he
  exact (hl.bill_link h).mono (by omega)

theorem signal_link (he : F.signalEffect cuts i j o ≠ 0) : span L 8 i j := by
  by_cases h : F.closeWeight i j o = 0
  · rw [signalEffect,h,mul_zero,zero_add] at he
    obtain ⟨l,_,hu⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul he)
    exact ((hl.portion_link (left_ne_zero_of_mul hu)).trans
      (hl.shift_link hk (right_ne_zero_of_mul hu))).mono (by omega)
  exact (hl.close_weight_link h).mono (by omega)

theorem signal_local (hs : SignalScale F.N F.d) (i : I) :
    DependsOn F.trial.law (L.scope (L.center i)) (F.signalCost cuts i) :=
  (hl.ready.signal_cost_jump hk hs i).reads _ fun _ _ he =>
    L.mem_scope.mpr ((hl.signal_link hk he).mono (by omega))

theorem both (ht : F.Margin B₁) (hp : F.Prices) (hs : SignalScale F.N F.d)
    (hi : i ∈ F.s.waiting) :
    CostControl F.trial.law F.N F.p (L.scope (L.center i)) (F.value i (cuts i) false) ∧
    CostControl F.trial.law F.N F.p (L.scope (L.center i)) (F.signalCost cuts i) :=
  ⟨hl.ready.hard_control ht hp hi (hk i) (hl.hard_local hi (hk i)),
    hl.ready.signal_control ht hp hi hk hs (hl.signal_local hk hs i)⟩

end Local
end RoundData

end LinearCycles.ListChoice
end
