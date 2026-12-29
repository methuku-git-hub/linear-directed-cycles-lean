module

public import LinearCycles.ProposalRange

/-! A nonzero charge to a row, test, or column yields a path of at most six radii. This includes columns on the removed side of the cut. -/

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

omit hl [Fintype I] [Fintype V] in
theorem family_eq (he : family F.s.item i q ≠ 0) : q.1 = i := by
  by_contra hn
  exact he (ite_eq_right hn)

theorem close_weight_link (he : F.closeWeight i j o ≠ 0) : span L 3 i j := by
  obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [← family_eq (left_ne_zero_of_mul hq)]
  refine hl.close_link (o := o) ?_
  by_contra hn
  exact right_ne_zero_of_mul hq (ite_eq_right hn)

theorem test_link (he : F.testCost q j o ≠ 0) : span L 5 q.1 j := by
  obtain ⟨a,ha,hu⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨t,ht,hh⟩ := exists_ne_zero_of_sum_ne_zero hu
  have hw := hl.shared (q := q) (t := t) (mem_tests.mp ha).2.2.1 (mem_rows.mp ht).2.2.1
  exact (hw.trans (hl.z_link (right_ne_zero_of_mul hh))).mono (by omega)

theorem test_weight_link (he : F.testWeight i j o ≠ 0) : span L 5 i j := by
  obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [← family_eq (left_ne_zero_of_mul hq)]
  exact hl.test_link (right_ne_zero_of_mul hq)

theorem global_rate_link (he : F.L.globalRate F.S F.D q t ≠ 0) : span L 2 q.1 t.1 := by
  obtain ⟨v,hv,hz⟩ := exists_ne_zero_of_sum_ne_zero he
  refine hl.shared hv ?_
  by_contra hn
  have hx (z : V) : ¬ rooted F.D (v,z) t := fun h => hn h.2.1
  simp [strongRate,distantRate,hx] at hz

theorem cut_link (hk : (F.old i).net.Proper κ) (he : (F.old i).net.altCol κ (.inr t) ≠ 0) :
    span L 2 i t.1 := by
  obtain ⟨q,hq,hu⟩ := hk.1.touched (lt_of_le_of_ne (Charges.alt_nn (hl.ready.valid i) κ _) (Ne.symm he))
  rw [← (Ready.price_low i hk hq).2]
  refine hl.global_rate_link (q := q) (t := t) ?_
  intro hz
  apply hu
  simp [old,Charges.net,charges,coefficient,hz]

theorem col_link (hk : (F.old i).net.Proper κ) (he : F.colCost i κ j o ≠ 0) : span L 6 i j := by
  obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero he
  exact ((hl.cut_link hk (left_ne_zero_of_mul hq)).trans
    (hl.global_link (right_ne_zero_of_mul hq))).mono (by omega)

theorem value_link (hk : (F.old i).net.Proper κ) (he : F.valueCost i κ j o ≠ 0) :
    span L 6 i j := by
  by_cases ha : F.closeWeight i j o = 0
  · by_cases hb : F.testWeight i j o = 0
    · refine hl.col_link hk (o := o) ?_
      intro h
      simp [valueCost,ha,hb,h] at he
    exact (hl.test_weight_link hb).mono (by omega)
  exact (hl.close_weight_link ha).mono (by omega)

theorem hard_local (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ) :
    DependsOn F.trial.law (L.scope (L.center i)) (F.value i κ false) :=
  (hl.ready.hard_cost_jump hi hk).reads _ fun _ _ he =>
    L.mem_scope.mpr ((hl.value_link hk he).mono (by omega))

end Local
end RoundData

end LinearCycles.ListChoice
end
