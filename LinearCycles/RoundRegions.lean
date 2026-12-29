module

public import LinearCycles.SelectionRounds

/-! Locations used in simultaneous selection. Every possible list and every end set is housed near its family center. -/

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

open DirectedCycles
structure Places (I V : Type) where
  graph : Digraph V
  radius : ℕ
  center : I → V

namespace Places
variable (L : Places I V)

def scope (v : V) := region L.graph L.radius L.center {v}
def group (s : State I V Ω) (v : V) := s.waiting.filter fun i => L.center i = v
def nearby (v : V) := around L.graph (2*L.radius) v

structure Located (D : Lists I V Ω) (N : ℕ) : Prop where
  volume : ∀ v, ((around L.graph (100*L.radius) v).card:ℝ) ≤ exp ((N:ℝ)^10)
  count : ∀ v, ((univ.filter fun i => L.center i = v).card:ℝ) ≤ exp ((N:ℝ)^10)
  ends : ∀ i v, v ∈ D.ends i → ReachWithin (undirected L.graph) L.radius (L.center i) v
  sites : ∀ i a v, v ∈ D.sites i a → ReachWithin (undirected L.graph) L.radius (L.center i) v

omit [Fintype V] [DecidableEq I] in
theorem mem_scope : i ∈ L.scope v ↔
    ReachWithin (undirected L.graph) (50*L.radius) v (L.center i) := by
  simp [scope,region,Region.Near]

variable {L}
namespace Located
variable (hl : L.Located D N)
include hl

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem link (h : D.reaches i j) :
    ReachWithin (undirected L.graph) (2*L.radius) (L.center i) (L.center j) := by
  obtain ⟨a,v,hv,he⟩ := h
  exact ((hl.ends i v he).trans (reverse_underlying (hl.sites j a v hv))).mono (by omega)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem joined (h : D.reaches i j) : j ∈ L.scope (L.center i) :=
  (L.mem_scope).mpr ((hl.link h).mono (by omega))

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem pair (a : Ω i) (hv : v ∈ D.sites i a) (hz : z ∈ D.sites i a) : z ∈ L.nearby v :=
  mem_around.mpr (((reverse_underlying (hl.sites i a v hv)).trans
    (hl.sites i a z hz)).mono (by omega))

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem near_count (v : V) : ((L.nearby v).card:ℝ) ≤ exp ((N:ℝ)^10) := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hl.volume v)
  exact fun _ hu => mem_around.mpr ((mem_around.mp hu).mono (by omega))

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem group_count (s : State I V Ω) (v : V) : ((L.group s v).card:ℝ) ≤ exp ((N:ℝ)^10) :=
  (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ _)))).trans (hl.count v)

end Located
end Places
end Lists

end LinearCycles.ListChoice
end
