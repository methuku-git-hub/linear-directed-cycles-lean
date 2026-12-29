module

public import LinearCycles.ActualComparison

/-! A successful proposal round yields a smaller waiting state with the required principal estimates and the updated cost and signal bounds. -/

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

theorem Current.advance (ht : F.Current k c₀ M Z) (hr : F.Ready)
    (ha : Account F.L F.S F.D F.B F.Γ F.Y F.σ F.ρ F.p k F.s)
    (hk : F.GoodCuts cuts) (hs : SignalScale F.N F.d) (hw : F.Thin)
    (hn : BudgetScale F.N) (hu : F.L.Adequate F.S F.D)
    (he : ∀ i v, v ∈ F.D.ends i → F.L.cap i v ≤ F.T i v)
    (hb : ∀ i v, v ∉ F.D.ends i → F.L.cap i v ≤ smallLoad F.N)
    (hx : Drawn F.trial F.T F.N F.τ x H f)
    (hl : F.D.SmallCharges F.s F.T F.N F.p x) (hp : F.Passed cuts x)
    (hd : F.S.paid F.D F.B F.s.item F.N F.p H) :
    ∃ t, F.D.Removed F.s t (served x H) f ∧
      F.D.Principal F.T F.S.metric F.N F.p (c₀*F.S.multiplier) F.S.fog (k+1) t ∧
      Account F.L F.S F.D (F.nextBoard k c₀ M x) (F.nextPremium x) (F.nextY cuts x)
        (F.nextWeak cuts x) (F.ρ-F.dropRate) F.p (k+1) t := by
  have hc := ht.actual hr (hr.removed hx) (hr.after_le _ _ _) hd
  obtain ⟨t,hrem,hg⟩ := hr.saved ha hk hs hw hu hx hl hp (ht.admissible x) hc
  have hh := hg.within hn ht.controlled.1.clock ht.later
  exact ⟨t,hrem,hg.bounds.principal ht.controlled ht.later rfl hh
    (hr.fixed_next (ht.admissible x)) he hb,hg⟩

end RoundData

end LinearCycles.ListChoice
end
