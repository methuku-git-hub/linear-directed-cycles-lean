module

public import LinearCycles.RoundRegions

/-! Combine one test per waiting family and one per nearby pair of sites. The bound on failure does not involve the total number of families or vertices. -/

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

def testMargin (N : ℕ) := exponent N - 4

theorem ChargeScale.room (hn : ChargeScale N) :
    (N:ℝ)^10 + (1 + (6*(N:ℝ)^10+5)) ≤ testMargin N := by
  have h₁ : (1:ℝ) ≤ N := by linarith only [hn.four]
  have h₂ := hn.four.trans (le_self_pow₀ h₁ (by decide : (10 : ℕ) ≠ 0))
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hn.four 2)
    (by positivity : 0 ≤ (N:ℝ)^10)
  unfold testMargin exponent
  linarith only [h₂,h₃]

def familyPass (s : State I V Ω) (Q : I → (∀ i, Option (Ω i)) → Prop)
    (x : ∀ i, Option (Ω i)) := ∀ i ∈ s.waiting, Q i x

def pairPass (L : Places I V) (U : V → V → (∀ i, Option (Ω i)) → Prop)
    (x : ∀ i, Option (Ω i)) := ∀ v, ∀ z ∈ L.nearby v, U v z x

include hl in
theorem Places.Located.choose (hn : ChargeScale N) (ha : D.Trial s p)
    (Q : I → (∀ i, Option (Ω i)) → Prop) (U : V → V → (∀ i, Option (Ω i)) → Prop)
    (hq : ∀ i ∈ s.waiting, Reliable ha.law (L.scope (L.center i)) (testMargin N) (Q i))
    (hu : ∀ v, ∀ z ∈ L.nearby v, Reliable ha.law (L.scope v) (testMargin N) (U v z)) :
    ∃ x, (independent ha.law).mass x ≠ 0 ∧ familyPass s Q x ∧ pairPass L U x := by
  let Y := fun v x => (∀ i ∈ L.group s v, Q i x) ∧ (∀ z ∈ L.nearby v, U v z x)
  have hy (v : V) : Reliable ha.law (L.scope v) (6*(N:ℝ)^10+5) (Y v) := by
    have hq' (i : I) (hi : i ∈ L.group s v) :
        Reliable ha.law (L.scope v) (testMargin N) (Q i) := by
      obtain ⟨hh,he⟩ := mem_filter.mp hi
      rw [← he]
      exact hq i hh
    exact (Reliable.many _ _ hq' (hl.group_count s v) hn.room).both
      (Reliable.many _ _ (hu v) (hl.near_count v) hn.room) le_rfl
  let A := fun v x => ¬Y v x
  have hb := point_bounds ha.law A (X := L.graph) (r := L.radius) (o := L.center)
    (by positivity : 0 ≤ (N:ℝ)^10) hl.volume
    (fun v x y hx hy' e => not_congr ((hy v).reads x y hx hy' e)) (fun v => (hy v).risk)
  obtain ⟨x,hx,hh⟩ := Family.choose _ _ hb (by positivity) le_rfl
  have he (v : V) : Y v x := not_not.mp (hh v)
  exact ⟨x,hx,fun i hi => (he (L.center i)).1 i (mem_filter.mpr ⟨hi,rfl⟩),fun v => (he v).2⟩

end Lists

end LinearCycles.ListChoice
end
