module

public import LinearCycles.ConflictRange

/-! A test supported near the root controls weighted rejection for every matching chosen after the proposals are exposed. -/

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

open DirectedCycles Rejection
variable {w : I → ℝ} {ρ y : ℝ}

def guardLoss (D : Lists I V Ω) (s : State I V Ω) (T : I → V → ℝ) (N : ℕ) (p : ℝ)
    (τ : I → ℝ) (w : I → ℝ) (u ρ : ℝ) :=
  Safe (D.conflict s T N p τ) w u ρ

structure RejectionTest (D : Lists I V Ω) (L : Places I V) (T : I → V → ℝ) (N : ℕ)
    (p y : ℝ) (τ : I → ℝ) (v : V) (w : I → ℝ) (u ρ : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  localizes : ∀ i, w i ≠ 0 → ReachWithin (undirected L.graph) (46*L.radius) v (L.center i)
  peak : ∀ i, w i ≤ ρ
  scale : 0 < ρ
  budget : 0 < u
  exponent : Lists.exponent N ≤ u/(2*(2^2*ρ))
  mean : p * (∑ i, D.chance T (p^4) y τ i * w i) +
    p^2 * (N:ℝ)^43 * (∑ i, w i) ≤ u/10

namespace RejectionTest
variable (hr : D.RejectionTest L T N p y τ v w u ρ)
include hr

include hl ht in
theorem reliable (hn : ChargeScale N) (hd : D.Short N) (hc : D.Capped s T)
    (hy : 0 ≤ y) (ha : D.Trial s p) (hsp : ha.Sparse) :
    Reliable ha.law (L.scope v) (Lists.exponent N) (D.guardLoss s T N p τ w u ρ) := by
  refine (Rejection.reliable ha.law (D.conflict s T N p τ) w (two_local _ _)
    (fun _ _ _ he hu => hl.edge_scope ht hn w hr.localizes he hu)
    hr.nonneg hr.budget hr.scale ?_).weaken (Subset.refl _) hr.exponent
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (ha.clash_bound ht hn hd hc hsp hy (p^4) τ i) (hr.nonneg i)) ?_
  refine le_trans ?_ hr.mean
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by ring)

theorem bound (hx : Drawn ha T N τ x H f) (hg : D.guardLoss s T N p τ w u ρ x) :
    ∑ i ∈ covered H, w i < u :=
  Rejection.loss _ _ hr.nonneg hr.scale hr.peak hg hx.matching

end RejectionTest
end Lists

end LinearCycles.ListChoice
end
