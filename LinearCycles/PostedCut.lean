module

public import LinearCycles.CutIncrement
public import LinearCycles.SecondFee

/-! The fixed-cut estimate plus the signal cost bounds the actual total cost after departures and the deletion of accepted weak hits. -/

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
variable {H : Finset (I × I)} {C : Finset I} {f : ∀ i, Ω i} {s' : State I V Ω}
  {B' : Board V} {M c₀ : ℝ} {Z : V × V → ℕ → ℝ}

namespace Ready
variable (hr : F.Ready) (hk : F.GoodCuts cuts) (hs : SignalScale F.N F.d)
include hr hk hs

theorem posted_minimum (hc : F.Compared x B' s') (i : I) :
    (F.posted x B' s' cuts i).net.minimum ≤
      (F.moved i true x).cost (cuts i) + F.signalCost cuts i x + feeRate F.N * F.maximum i x := by
  refine le_trans ?_ (add_le_add le_rfl (hr.fee_sum x i (cuts i)))
  exact Capacity.cost_change (cuts i) (D := F.moved i true x)
    (g := fun q => family F.s.item i q * (F.row false q x * F.extra cuts q x))
    (u := fun q => family F.s.item i q * F.allowanceRow x q)
    (posted_row hc i) (fun _ hq => hr.posted_direct hk hs hc i hq)
    (hr.posted_link hc cuts i) (hr.posted_column hc cuts i)

theorem posted_total (hx : Drawn F.trial F.T F.N F.τ x H f)
    (hl : F.D.SmallCharges F.s F.T F.N F.p x)
    (hc : F.Compared x B' (hr.after x (served x H) f))
    (hi : i ∈ (hr.after x (served x H) f).waiting) :
    F.L.total F.S F.D B' (F.nextPremium x) (F.nextY cuts x) (F.ρ-F.dropRate)
      (hr.after x (served x H) f).item i ≤ F.estimate i (cuts i) x + F.signalCost cuts i x := by
  let t := hr.after x (served x H) f
  change (F.posted x B' t cuts i).net.total ≤ _
  have hm : (F.posted x B' t cuts i).net.mass = rawAmount t i := Limits.mass _ _ _ _ _ _ _ _
  rw [Capacity.total,hm,estimate,value,mass_eq]
  refine (add_le_add (hr.quadratic_paid hx hl hi) (hr.posted_minimum hk hs hc i)).trans_eq ?_
  unfold fees feeRate
  ring

end Ready
end RoundData

end LinearCycles.ListChoice
end
