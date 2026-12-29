module

public import LinearCycles.OfferVolume

/-! Bound the total weight in the vicinity of a fixed offer. The same counting lemma takes either a single family or all the strong-root columns. -/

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

omit [Fintype V] in
theorem local_root (hs : StrongCap F.D F.s w) (hw : 0 ≤ w) (i : I) (v : V) :
    (∑ q ∈ pairRows F.D (v,v), family F.s.item i q) ≤ w := by
  by_cases he : F.D.strong i v
  · refine le_trans ?_ (hs i v he)
    rw [← site_sum]
    simp only [family,← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => F.s.nonneg _ _)
    intro q hq
    obtain ⟨ht,hi⟩ := mem_filter.mp hq
    exact mem_siteRows.mpr ⟨hi,(mem_filter.mp ht).2.2.1⟩
  have ht : ∀ q ∈ pairRows F.D (v,v), family F.s.item i q = 0 := by
    intro q hq
    have hx : F.D.strong q.1 v := (mem_filter.mp hq).2.1
    unfold family
    exact ite_eq_right (fun eq : q.1 = i => he (eq ▸ hx))
  rwa [sum_eq_zero ht]

namespace Ready
variable (hr : F.Ready)
include hr

theorem close_sum (hw : ∀ q, 0 ≤ W q) (hu : 0 ≤ u)
    (hh : ∀ v, (∑ q ∈ pairRows F.D (v,v), W q) ≤ u) (j : I) (o : Option (Ω j)) :
    ∑ q, W q * Law.flag (F.S.closeOffer F.D q j) o ≤ F.reach * u := by
  let H := F.neighborhood (F.D.offered j o)
  have hn (q : Item Ω) (v : V) : 0 ≤ if rooted F.D (v,v) q then W q else 0 := by
    split <;> [exact hw _;exact le_rfl]
  refine le_trans (b := ∑ q, ∑ v ∈ H, if rooted F.D (v,v) q then W q else 0)
    (sum_le_sum fun q _ => ?_) ?_
  · rw [Law.flag]
    split
    next he =>
      obtain ⟨v,hv,h₁,z,hz,hd⟩ := he
      have hm : v ∈ H := neighbor hz ((F.S.metric.symm _ _).le.trans hd)
      refine le_trans ?_ (single_le_sum (fun w _ => hn q w) hm)
      rw [ite_eq_left (show rooted F.D (v,v) q from ⟨h₁,hv,hv⟩),mul_one]
    rw [mul_zero]
    exact sum_nonneg (fun v _ => hn q v)
  rw [sum_comm]
  simp only [← sum_filter]
  refine (sum_le_sum (s := H) fun v _ => hh v).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hr.offer_radius j o) hu

theorem close_family (hs : StrongCap F.D F.s w) (hw : 0 ≤ w) (i j : I) (o : Option (Ω j)) :
    ∑ q, family F.s.item i q * Law.flag (F.S.closeOffer F.D q j) o ≤ F.reach * w :=
  hr.close_sum (family_nn hr.round.weight i) hw (local_root hs hw i) j o

theorem close_all (j : I) (o : Option (Ω j)) :
    ∑ q, F.s.item q * Law.flag (F.S.closeOffer F.D q j) o ≤ F.reach * (F.N:ℝ)^(2*F.K) :=
  hr.close_sum hr.round.weight (by positivity) (fun v =>
    (weighted_lower hr.base hr.round.weight _).trans (hr.enforced.roots v)) j o

end Ready
end RoundData

end LinearCycles.ListChoice
end
