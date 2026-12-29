module

public import LinearCycles.ContactMass

/-! The weight of rows receiving a weak hit is bounded by the exposure. Each visited site is charged only with the budget of its own target family. -/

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

def weak (F : RoundData I V Ω) (q : Item Ω) (x : Proposals Ω) :=
  ∃ j, weakOffer F.D q j (x j)

def sensitive (F : RoundData I V Ω) (q : Item Ω) (x : Proposals Ω) :=
  F.weak q x ∧ F.D.exposure F.T q.1 x < 2*Lists.allowance F.N

namespace Ready
variable (hr : F.Ready)
include hr

theorem exposure_nn (i : I) (x : Proposals Ω) : 0 ≤ F.D.exposure F.T i x :=
  sum_nonneg fun _ _ => hr.round.pins.bill_nn _ _ _ _

theorem maximum_nn (i : I) (x : Proposals Ω) : 0 ≤ F.maximum i x :=
  le_min (hr.exposure_nn _ _) (by unfold Lists.allowance; positivity)

theorem exposure_mean (i : I) :
    F.P.mean (F.D.exposure F.T i) ≤ F.p * endCount F.N :=
  (sum_mean F.trial.law (F.D.weakPay F.T i)).le.trans (F.trial.weak_mean hr.round.pins
    (fun v => (hr.round.load v).trans hr.round.rate) i)

theorem maximum_mean (i : I) :
    F.P.mean (F.maximum i) ≤ F.p * endCount F.N :=
  (F.P.mono fun _ => min_le_left _ _).trans (hr.exposure_mean i)

theorem cost_site (i : I) (v : V) (hv : ¬ F.D.strong i v) :
    (∑ q, if v ∈ F.D.foot q then family F.s.item i q else 0) ≤ F.T i v := by
  rw [← sum_filter]
  simp only [family,← sum_filter]
  refine le_trans ?_ (hr.round.capped.bound hr.round.pins
    (show v ∈ F.D.ends i from Classical.byContradiction fun hh => hv (F.D.covers _ _ hh)))
  rw [← site_sum]
  refine le_of_eq (congrArg (fun J => ∑ q ∈ J, F.s.item q) ?_)
  ext q
  simp [siteRows,and_comm]

theorem weak_cost (i j : I) (o : Option (Ω j)) :
    (∑ q, if weakOffer F.D q j o then family F.s.item i q else 0) ≤ F.D.weakPay F.T i j o := by
  let g (q : Item Ω) (v : V) := if F.D.weakHit i j v then
    (if v ∈ F.D.foot q then family F.s.item i q else 0) else 0
  have hn (q v) : 0 ≤ g q v := by
    unfold g
    split_ifs <;> first | exact le_rfl | exact Limits.family_nn hr.round.weight _ _
  refine le_trans (b := ∑ q, ∑ v ∈ F.D.offered j o, g q v) (sum_le_sum fun q _ => ?_) ?_
  · by_cases hi : q.1 = i
    · split
      next he =>
        obtain ⟨v,hv,hz,hw⟩ := he
        rw [hi] at hw
        exact le_trans (by simp [g,hw,hv]) (single_le_sum (fun v _ => hn q v) hz)
      exact sum_nonneg fun v _ => hn q v
    simpa [family,hi] using sum_nonneg (s := F.D.offered j o) (fun v _ => hn q v)
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  by_cases he : F.D.weakHit i j v
  · simpa only [g,he,↓reduceIte] using hr.cost_site i v he.2
  simp [g,he]

theorem weak_mass (i : I) (x : Proposals Ω) :
    (∑ q, if F.weak q x then family F.s.item i q else 0) ≤ F.D.exposure F.T i x := by
  refine le_trans ?_ (sum_le_sum (s := univ) fun j _ => hr.weak_cost i j (x j))
  rw [sum_comm]
  refine sum_le_sum fun q _ => ?_
  have hh (j : I) : 0 ≤ if weakOffer F.D q j (x j) then family F.s.item i q else 0 := by
    split <;> [exact Limits.family_nn hr.round.weight _ _;exact le_rfl]
  split
  next he =>
    obtain ⟨j,hj⟩ := he
    exact le_trans (by simp [hj]) (single_le_sum (fun j _ => hh j) (mem_univ j))
  exact sum_nonneg fun j _ => hh j

end Ready
end RoundData

end LinearCycles.ListChoice
end
