module

public import LinearCycles.LocalChanges

/-! Paths between family centres forced by the three terms in a proposal's sensitivity and by a premium change. -/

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


abbrev span (L : Places I V) (m : ℕ) (i j : I) :=
  ReachWithin (undirected L.graph) (m*L.radius) (L.center i) (L.center j)

structure Local (F : RoundData I V Ω) (L : Places I V) : Prop where
  ready : F.Ready
  placed : L.Located F.D F.N
  close : ∀ v z, F.S.metric.dist v z ≤ 4*(F.S.height:ℝ) →
    ReachWithin (undirected L.graph) L.radius v z

namespace Local
variable (hl : F.Local L)
include hl

theorem shared (hv : v ∈ F.D.foot q) (hz : v ∈ F.D.foot t) : span L 2 q.1 t.1 :=
  ((hl.placed.sites q.1 q.2 v hv).trans
    (reverse_underlying (hl.placed.sites t.1 t.2 v hz))).mono (by omega)

theorem close_link (he : F.S.closeOffer F.D q j o) : span L 3 q.1 j := by
  obtain ⟨v,hv,_,z,hz,hd⟩ := he
  exact ((hl.placed.sites q.1 q.2 v hv).trans ((hl.close v z hd).trans
    (reverse_underlying (hl.placed.offered_range hz)))).mono (by omega)

theorem bill_link (he : F.weakBill i j o ≠ 0) : span L 2 i j :=
  hl.placed.link (bill_reaches hl.ready.round.pins he)

theorem z_link (he : F.zCost q j o ≠ 0) : span L 3 q.1 j := by
  by_cases hx : F.S.relevant F.D q j o
  · rcases hx with h|⟨v,hv,hz,_⟩
    · exact hl.close_link h
    exact ((hl.placed.sites q.1 q.2 v hv).trans
      (reverse_underlying (hl.placed.offered_range hz))).mono (by omega)
  by_cases hy : F.weakBill q.1 j o ≠ 0
  · exact (hl.bill_link hy).mono (by omega)
  by_cases hj : j = q.1
  · subst j
    exact .refl _ _
  exfalso
  apply he
  simp [zCost,Scheme.sensitivity,movement,Law.flag,hx,show F.D.weakPay F.T q.1 j o = 0
    from not_ne_iff.mp hy,hj]

theorem rate_link (he : F.D.rate F.T (F.p^4) i l ≠ 0) : span L 2 i l := by
  obtain ⟨v,hv,_⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul he)
  obtain ⟨_,hh,ht⟩ := (mem_filter.mp hv).2
  have hz : v ∈ F.D.ends l := by
    by_contra hn
    have hp := F.trial.pos
    rw [hl.ready.round.pins.outside _ _ hn] at ht
    exact (not_le_of_gt (by positivity)) ht
  exact ((hl.placed.ends i v hh).trans (reverse_underlying (hl.placed.ends l v hz))).mono
    (by omega)

theorem e_link (he : F.eCost i j o ≠ 0) : span L 4 i j := by
  obtain ⟨l,_,hu⟩ := exists_ne_zero_of_sum_ne_zero he
  have hh := left_ne_zero_of_mul hu
  have hb := right_ne_zero_of_mul hu
  unfold Lists.factor at hh
  split at hh
  · have hd := hl.rate_link (left_ne_zero_of_mul (right_ne_zero_of_mul hh))
    unfold freshCharge at hb
    split at hb
    · have hw : span L 2 l j := hl.placed.link (bill_reaches hl.ready.round.pins hb)
      exact (hd.trans hw).mono (by omega)
    exact (hb rfl).elim
  exact (hh rfl).elim

theorem global_link (he : F.globalCost q j o ≠ 0) : span L 4 q.1 j := by
  by_cases hz : F.zCost q j o = 0
  · rw [globalCost,hz,zero_add] at he
    exact hl.e_link he
  exact (hl.z_link hz).mono (by omega)

end Local
end RoundData

end LinearCycles.ListChoice
end
