module

public import LinearCycles.RoundChoice

/-! Every edge that can contribute to rejection joins nearby centers. This covers a common heavy target even if the two lists have no site in common. -/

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

namespace Places.Located
include hl

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem offered_range {a : Option (Ω i)} (hv : v ∈ D.offered i a) :
    ReachWithin (undirected L.graph) L.radius (L.center i) v := by
  cases a
  · simp [offered] at hv
  exact hl.sites _ _ _ hv

include ht
omit [∀ i, Fintype (Ω i)] in
theorem clash_range (hn : ChargeScale N)
    (he : D.conflict s T N p τ (i,j) x) :
    ReachWithin (undirected L.graph) (4*L.radius) (L.center i) (L.center j) := by
  by_cases hij : i = j
  · subst j
    exact .refl _ _
  unfold conflict clashes edge at he
  rw [ite_eq_right hij] at he
  obtain ⟨v,hi,hj⟩ := not_disjoint_iff.mp he
  cases v
  next v =>
    have ha := hl.offered_range (inl_mem_disjSum.mp hi)
    have hb := hl.offered_range (inl_mem_disjSum.mp hj)
    exact (ha.trans (reverse_underlying hb)).mono (by omega)
  next q =>
    have ha := hl.link (bill_reaches ht (hn.cut.trans_le (mem_label.mp hi)).ne')
    have hb := hl.link (bill_reaches ht (hn.cut.trans_le (mem_label.mp hj)).ne')
    exact ((reverse_underlying ha).trans hb).mono (by omega)

omit [∀ i, Fintype (Ω i)] in
theorem edge_range (hn : ChargeScale N) {e : I × I}
    (he : D.conflict s T N p τ e x) (hi : i ∈ Rejection.ends e) (hj : j ∈ Rejection.ends e) :
    ReachWithin (undirected L.graph) (4*L.radius) (L.center i) (L.center j) := by
  obtain ⟨a,b⟩ := e
  have hh := hl.clash_range ht hn he
  simp only [Rejection.ends,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact .refl _ _
  · exact hh
  · exact reverse_underlying hh
  exact .refl _ _

omit [∀ i, Fintype (Ω i)] in
theorem edge_scope (hn : ChargeScale N) (w : I → ℝ)
    (hw : ∀ i, w i ≠ 0 → ReachWithin (undirected L.graph) (46*L.radius) v (L.center i))
    {e : I × I} (he : D.conflict s T N p τ e x) (hc : Allocation.amount Rejection.ends w e ≠ 0) :
    Rejection.ends e ⊆ L.scope v := by
  obtain ⟨i,hi,hu⟩ := exists_ne_zero_of_sum_ne_zero hc
  intro j hj
  exact L.mem_scope.mpr (((hw i hu).trans (hl.edge_range ht hn he hi hj)).mono (by omega))

end Places.Located
end Lists

end LinearCycles.ListChoice
end
