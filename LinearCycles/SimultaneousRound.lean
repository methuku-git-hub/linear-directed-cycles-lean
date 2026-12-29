module

public import LinearCycles.SignalRange
public import LinearCycles.LossSample

/-! Use both local cost estimates in the same draw as the matching and small-charge tests, then carry the accepted families through the deterministic update. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}
variable (hs : S.LossScale N K B₁ d)

include hs in
theorem sample_at [Fintype V] [∀ i, Nonempty (Ω i)]
    (he : p = trialRate N B₁) (hg : S.Controlled N p c M) (hk : goal N/2 ≤ phase N p k)
    (ht : D.Pins T N) (hl : L.Located D N) (hd : D.Short N)
    (hpr : D.Principal T S.metric N p (c*S.multiplier) S.fog k s)
    (ha : D.Trial s p)
    (hc : S.Affordable D (S.board N p c M k Z) s.item N)
    (hp : PremiumCap D s T p y τ N K) (hy : 0 ≤ y)
    (hρ : StrongCap D s (trialRate N (d/2+K)))
    (A F : I → (∀ i, Option (Ω i)) → ℝ)
    (hA : ∀ i ∈ s.waiting, CostControl ha.law N p (L.scope (L.center i)) (A i))
    (hF : ∀ i ∈ s.waiting, CostControl ha.law N p (L.scope (L.center i)) (F i)) :
    ∃ x H f, Drawn ha T N τ x H f ∧ D.SmallCharges s T N p x ∧
      (∀ i ∈ s.waiting, costPass ha.law N p (A i) x) ∧
      (∀ i ∈ s.waiting, costPass ha.law N p (F i) x) ∧
      S.paid D (S.board N p c M k Z) s.item N p H := by
  subst p
  exact sample hs hg hk ht hl hd hpr ha hc hp hy hρ A F hA hF

end Scheme


namespace RoundData
open Lists Scheme Limits
variable [Fintype V] {F : RoundData I V Ω} {q t : Item Ω}
    {c : Item Ω ⊕ Item Ω} {R U : Retained V} {i j l : I} {a : V × V}
    {x y : Proposals Ω} {v z : V} {w u : ℝ} {b : Bool}
    {κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {H : Finset (I × I)} {C : Finset I} {f : ∀ i, Ω i} {s' : State I V Ω}
  {B' : Board V} {M c₀ : ℝ} {Z : V × V → ℕ → ℝ}
variable {L : Places I V} {B₁ : ℕ} [∀ i, Nonempty (Ω i)]

theorem Current.simultaneous (ht : F.Current k c₀ M Z) (hl : F.Local L)
    (hw : F.Margin B₁) (hp : F.Prices) (hL : F.S.LossScale F.N F.K B₁ F.d)
    (hs : SignalScale F.N F.d) (hk : F.GoodCuts cuts) :
    ∃ x H f, Drawn F.trial F.T F.N F.τ x H f ∧ F.D.SmallCharges F.s F.T F.N F.p x ∧
      F.Passed cuts x ∧ F.S.paid F.D F.B F.s.item F.N F.p H := by
  have hr := hl.ready
  have hc := hr.affordable
  rw [ht.board] at hc
  have hg : PremiumCap F.D F.s F.T F.p (steepness F.N F.d) F.τ F.N F.K := hr.enforced.roots
  obtain ⟨x,H,f,hx,he,h₁,h₂,hd⟩ := sample_at hL hw.small ht.controlled ht.before
    hr.round.pins hl.placed hr.round.short ht.principal F.trial hc hg hr.endScale.nn
    hw.strong (fun i => F.value i (cuts i) false) (F.signalCost cuts)
    (fun _ hi => (hl.both hk hw hp hs hi).1) (fun _ hi => (hl.both hk hw hp hs hi).2)
  rw [← ht.board] at hd
  exact ⟨x,H,f,hx,he,fun i hi => ⟨h₁ i hi,h₂ i hi⟩,hd⟩

theorem Current.successor (ht : F.Current k c₀ M Z) (hl : F.Local L)
    (ha : Account F.L F.S F.D F.B F.Γ F.Y F.σ F.ρ F.p k F.s)
    (hw : F.Margin B₁) (hp : F.Prices) (hL : F.S.LossScale F.N F.K B₁ F.d)
    (hs : SignalScale F.N F.d) (hn : BudgetScale F.N) (hu : F.L.Adequate F.S F.D)
    (he : ∀ i v, v ∈ F.D.ends i → F.L.cap i v ≤ F.T i v)
    (hb : ∀ i v, v ∉ F.D.ends i → F.L.cap i v ≤ smallLoad F.N) :
    ∃ x H f t cuts, Drawn F.trial F.T F.N F.τ x H f ∧ F.D.SmallCharges F.s F.T F.N F.p x ∧
      F.D.Removed F.s t (served x H) f ∧
      F.D.Principal F.T F.S.metric F.N F.p (c₀*F.S.multiplier) F.S.fog (k+1) t ∧
      Account F.L F.S F.D (F.nextBoard k c₀ M x) (F.nextPremium x) (F.nextY cuts x)
        (F.nextWeak cuts x) (F.ρ-F.dropRate) F.p (k+1) t := by
  obtain ⟨cuts,hk⟩ := hl.ready.choose
  obtain ⟨x,H,f,hx,hc,hpass,hd⟩ := ht.simultaneous hl hw hp hL hs hk
  obtain ⟨t,hrem,hpr,hacc⟩ :=
    ht.advance hl.ready ha hk hs hw.toThin hn hu he hb hx hc hpass hd
  exact ⟨x,H,f,t,cuts,hx,hc,hrem,hpr,hacc⟩

end RoundData

end LinearCycles.ListChoice
end
