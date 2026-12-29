module

public import LinearCycles.MatchingTest

/-! Apply the local lemma before selecting any matching. The two charge tests are included for every waiting family. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
open Filter Sampling
variable {N : ℕ} {p : ℝ}
variable {D : Lists I V Ω} {i j : I} {v z : V} {s t : State I V Ω}
    {T : I → V → ℝ} {τ : I → ℝ} {c ε u : ℝ} {g : Gauge V}
variable [Fintype V] (h : Window N p c ε) (ht : D.Pins T N)
  (hs : D.Principal T g N p c ε k s) (hp : Protected T p N k s τ)
  (hk : goal N / 2 ≤ phase N p k)
variable {x : ∀ i, Option (Ω i)} {C : Finset I} {f : ∀ i, Ω i} {H : Finset (I × I)}
variable {L : Places I V} (hl : L.Located D N) {ha : D.Trial s p}

include hl ht
theorem Places.Located.sample [∀ i, Nonempty (Ω i)] (hn : ChargeScale N)
    (ha : D.Trial s p) (hu : p ≤ heavyCut N) (hd : D.Short N) (hc : D.Capped s T)
    (hsp : ha.Sparse) (τ : I → ℝ)
    (Q : I → (∀ i, Option (Ω i)) → Prop) (U : V → V → (∀ i, Option (Ω i)) → Prop)
    (hq : ∀ i ∈ s.waiting, Reliable ha.law (L.scope (L.center i)) (exponent N - 2) (Q i))
    (hp : ∀ v, ∀ z ∈ L.nearby v, Reliable ha.law (L.scope v) (testMargin N) (U v z)) :
    ∃ x H f, Drawn ha T N τ x H f ∧ D.SmallCharges s T N p x ∧ familyPass s Q x ∧ pairPass L U x := by
  let A := fun i x =>
    within (D.light T (p^4) (heavyCut N) i) (allowance N/2) x ∧
    within (D.tinyPay T (p^4) i) (p*fineRate N) x
  have hh (i : I) (hi : i ∈ s.waiting) :
      Reliable ha.law (L.scope (L.center i)) (testMargin N) (fun x => A i x ∧ Q i x) := by
    have hlink : ∀ l, D.reaches i l → l ∈ L.scope (L.center i) := fun _ h => hl.joined h
    have h₁ := ha.light_bound ht hn hc hsp hu (p^4) i hlink
    have h₂ := ha.tiny_risk ht hn hd hc hu i hlink
    have h₃ : Reliable ha.law (L.scope (L.center i)) (exponent N - 2) (A i) :=
      h₁.both h₂ (by linarith)
    exact h₃.both (hq i hi) (by unfold testMargin; linarith)
  obtain ⟨x,hx,hw,he⟩ := hl.choose hn ha (fun i x => A i x ∧ Q i x) U hh hp
  obtain ⟨H,f,hf⟩ := ha.drawn T N τ hx
  exact ⟨x,H,f,hf,⟨fun i hi => (hw i hi).1.1,fun i hi => (hw i hi).1.2⟩,
    fun i hi => (hw i hi).2,he⟩

end Lists

end LinearCycles.ListChoice
end
