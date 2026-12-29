module

public import LinearCycles.RoundDirect
public import LinearCycles.MultiplierMovement

/-! Count nearby proposal sites in either order. A close offer sees a strong root of the affected list within four times the height. -/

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

def neighborhood (F : RoundData I V Ω) (H : Finset V) :=
  H.biUnion fun v => F.S.vicinity v (4 * (F.S.height:ℝ))

omit [Fintype I] [DecidableEq I] in
theorem neighbor (hv : v ∈ H) (he : F.S.metric.dist v z ≤ 4 * (F.S.height:ℝ)) :
    z ∈ F.neighborhood H := mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,he⟩⟩

def reach (F : RoundData I V Ω) := (F.N:ℝ)^2 * exp (4*F.S.horizon)

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem reach_nn (F : RoundData I V Ω) : 0 ≤ F.reach := by unfold reach; positivity

namespace Ready
variable (hr : F.Ready)
include hr

theorem neighborhood_size (hh : (H.card:ℝ) ≤ (F.N:ℝ)^2) :
    ((F.neighborhood H).card:ℝ) ≤ F.reach := by
  have ht : 1 ≤ 4 * (F.S.height:ℝ) := by
    linarith only [level_one hr.round.geo.order.top]
  have hu := mul_le_mul_of_nonneg_right hr.round.geo.volume.wide
    (Nat.cast_nonneg F.S.height (α := ℝ))
  have ha := mul_nonneg (zero_le_two.trans hr.round.geo.growth.large)
    (Nat.cast_nonneg F.S.height (α := ℝ))
  have hl : F.A * (4 * (F.S.height:ℝ)) ≤ 4*F.S.horizon := by
    unfold horizon
    linarith only [hu,ha]
  refine le_trans (Nat.cast_le.mpr (card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun v _ => (hr.round.geo.volume.bound v _ ht).trans
    (exp_le_exp.mpr hl)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hh (exp_pos _).le

theorem close_mean (q : Item Ω) :
    ∑ j, (F.trial.law j).mean (Law.flag (F.S.closeOffer F.D q j)) ≤ F.reach * F.p := by
  let H := F.neighborhood (F.D.foot q)
  refine le_trans (b := ∑ j, (F.trial.law j).mean
    (fun a => ∑ z ∈ H, F.D.seen z j a)) (sum_le_sum fun j _ => (F.trial.law j).mono fun a => ?_) ?_
  · rw [Law.flag]
    split
    next he =>
      obtain ⟨v,hv,_,z,hz,hd⟩ := he
      refine le_trans ?_ (single_le_sum (f := fun w => F.D.seen w j a)
        (fun w _ => F.D.seen_nn w j a) (show z ∈ H from neighbor hv hd))
      simp [seen,hz]
    exact sum_nonneg fun z _ => F.D.seen_nn z j a
  simp only [Law.sum]
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ H, F.p) (sum_le_sum fun z _ => ?_) ?_
  · rw [← sum_mean F.trial.law (F.D.seen z)]
    exact (F.D.mean_visit F.trial.law z).le.trans ((hr.round.load z).trans hr.round.rate)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hr.neighborhood_size (hr.round.short.length q.1 q.2)) F.trial.pos.le

theorem offer_radius (j : I) (o : Option (Ω j)) :
    ((F.neighborhood (F.D.offered j o)).card:ℝ) ≤ F.reach := by
  refine hr.neighborhood_size ?_
  cases o
  · simp [no_offer]
  exact hr.round.short.length _ _

end Ready
end RoundData

end LinearCycles.ListChoice
end
