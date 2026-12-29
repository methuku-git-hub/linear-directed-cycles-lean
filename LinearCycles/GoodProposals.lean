module

public import LinearCycles.CostPowers

/-! Joint selection of proposals and a matching. Two cost inequalities are imposed per family, with one weighted rejection bound at each nearby site pair. -/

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

include ht hl hs h in
theorem good_proposals [∀ i, Nonempty (Ω i)] (hn : ChargeScale N)
    (hd : D.Short N) (ha : D.Trial s p)
    (A B : I → (∀ i, Option (Ω i)) → ℝ) (τ : I → ℝ)
    (w : V → V → I → ℝ) (b ρ : V → V → ℝ) {y : ℝ} (hy : 0 ≤ y)
    (hA : ∀ i ∈ s.waiting, CostControl ha.law N p (L.scope (L.center i)) (A i))
    (hB : ∀ i ∈ s.waiting, CostControl ha.law N p (L.scope (L.center i)) (B i))
    (hw : ∀ v, ∀ z ∈ L.nearby v, D.RejectionTest L T N p y τ v (w v z) (b v z) (ρ v z)) :
    ∃ x H f, Drawn ha T N τ x H f ∧ D.SmallCharges s T N p x ∧
      (∀ i ∈ s.waiting, A i x ≤ (independent ha.law).mean (A i) + precision N p) ∧
      (∀ i ∈ s.waiting, B i x ≤ (independent ha.law).mean (B i) + precision N p) ∧
      ∀ v, ∀ z ∈ L.nearby v, ∑ i ∈ Rejection.covered H, w v z i < b v z := by
  let Q := fun i x => costPass ha.law N p (A i) x ∧ costPass ha.law N p (B i) x
  let U := fun v z => D.guardLoss s T N p τ (w v z) (b v z) (ρ v z)
  have hq (i : I) (hi : i ∈ s.waiting) :
      Reliable ha.law (L.scope (L.center i)) (exponent N - 2) (Q i) :=
    ((hA i hi).reliable hn.pos ha.pos).both ((hB i hi).reliable hn.pos ha.pos) (by linarith)
  have hsp := hs.sparse h ht ha
  have hu (v : V) (z : V) (hz : z ∈ L.nearby v) :
      Reliable ha.law (L.scope v) (testMargin N) (U v z) :=
    ((hw v z hz).reliable ht hl hn hd hs.ends hy ha hsp).weaken
      (Subset.refl _) (by unfold testMargin; linarith)
  obtain ⟨x,H,f,hx,hc,hf,hr⟩ := hl.sample ht hn ha h.rate hd hs.ends hsp τ Q U hq hu
  exact ⟨x,H,f,hx,hc,fun i hi => (hf i hi).1,fun i hi => (hf i hi).2,
    fun v z hz => (hw v z hz).bound hx (hr v z hz)⟩

end Lists

end LinearCycles.ListChoice
end
