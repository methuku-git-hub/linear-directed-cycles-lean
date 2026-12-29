module

public import LinearCycles.PostedCut

/-! Pass the budget to the next waiting state after all erasures. The comparison and the two successful cost tests suffice for this deterministic step. -/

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

structure Account (L : Limits I V) (S : Scheme V) (D : Lists I V Ω) (B : Board V)
    (Γ Y σ : I → ℝ) (ρ p : ℝ) (k : ℕ) (s : State I V Ω) : Prop where
  bounds : L.Enforced S D B Γ Y s.item
  signals : ∀ i, σ i ≤ threshold L.size
  costs : ∀ i ∈ s.waiting, L.total S D B Γ Y ρ s.item i ≤ budget L.size p k (σ i)

omit [Fintype V] in
theorem Account.within {L : Limits I V} {S : Scheme V} {D : Lists I V Ω} {B : Board V}
    {Γ Y σ : I → ℝ} {ρ p : ℝ} {s : State I V Ω} (ha : Account L S D B Γ Y σ ρ p k s)
    (hn : BudgetScale L.size) (hc : Clock L.size p) (hk : goal L.size/2 ≤ phase L.size p k) :
    L.Within S D B Γ Y ρ s :=
  fun i hi => (ha.costs i hi).trans (budget_bound hn hc hk (ha.signals i))

theorem Ready.saved (hr : F.Ready)
    (ha : Account F.L F.S F.D F.B F.Γ F.Y F.σ F.ρ F.p k F.s)
    (hk : F.GoodCuts cuts) (hs : SignalScale F.N F.d) (ht : F.Thin)
    (hu : F.L.Adequate F.S F.D) (hx : Drawn F.trial F.T F.N F.τ x H f)
    (hl : F.D.SmallCharges F.s F.T F.N F.p x) (hp : F.Passed cuts x)
    (hb : B'.Admissible) (hc : F.Compared x B' (hr.after x (served x H) f)) :
    ∃ t, F.D.Removed F.s t (served x H) f ∧
      Account F.L F.S F.D B' (F.nextPremium x) (F.nextY cuts x)
        (F.nextWeak cuts x) (F.ρ-F.dropRate) F.p (k+1) t := by
  obtain ⟨t,hrem,_,he,hh⟩ := (hr.fixed_next (x := x) (cuts := cuts) hb).finish hu (hr.removed hx)
  refine ⟨t,hrem,he,fun i => hr.next_bound hk (ha.signals i) x,?_⟩
  intro i hi
  rw [hrem.waiting] at hi
  have hw := (mem_sdiff.mp hi).1
  exact (hh i).trans ((hr.posted_total hk hs hx hl hc hi).trans
    (hr.budget_step hk hs ht hx.support hp hw (ha.costs i hw)))

end RoundData

end LinearCycles.ListChoice
end
