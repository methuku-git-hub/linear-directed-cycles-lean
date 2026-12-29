module

public import LinearCycles.RowTests
public import LinearCycles.IndividualResult

/-! Impose the individual tests for all entries of the local table at once. Every recorded turn is covered since each of its cores has at least one supported site. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards Law
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
open Encounters
variable {s} {A : Finset (Place s.p × V)} {f : ∀ b : s.Core, b.words → ℝ}
  {I : Type} {U : Finset I} {z : I → V} {ω t M : ℝ}
variable (a : s.Ready D₂ F₀) (ht' : MomentRate α M ω u C t)
  (hv : LinearVisits (walkMetric ht e s.p s.w) U z M)
namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1)

    (hr : ReserveScale s.size) (h : StampScale s.p.radius s.size)
    {J₀ n : ℕ} {J : ℕ → Coordinate V}
    (s₁ : Stage (G.firstGuard hg hr (turnCosts a h)) s.p J n F₀ D₂)
    (he : Exponents J₀ d D₂ F₀)
    {x : Draw X s.turn.Ω}

def coreTests (v : V) : Draw X s.turn.Ω → Prop :=
  byTable v (fun z (i : s.Index z) x => (s.atIndex z i).sites.site v ≠ 0 →
    (s.atIndex z i).beginTest a ht' s₁ v x)

theorem core_test (hl : 400 ≤ D₂) (v : V) :
    Reliable G.law (s.nearCoords v) (Guards.allowance s.size 7) (G.coreTests a ht' hg hr h s₁ v) := by
  refine G.table_tests (m := 5) _ s.width fun z i => ?_
  exact Reliable.whenever _ fun hv =>
    (s.atIndex z i).begin_reliable a ht' s₁ hl hv (G.core_volume v) (G.arc_window hg hr a h v) le_rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {n' : ℕ} {ρ' δ' : ℝ} {E' : Experiment (G.offerLaw ι) V ρ' δ' s.size}
    {J' : ℕ → ι} (s₂ : Stage E' s.p J' n' F₀ D₂) {y : ι → Bool}

def nextCoreTests (ha : G.coreTests a ht' hg hr h s₁ v x) (y : ι → Bool) :=
  ∀ z, ∀ hz : z ∈ s.tableAt v x, ∀ i : s.Index z, ∀ hv : (s.atIndex z i).sites.site v ≠ 0,
    (s.atIndex z i).finishTest a ht' s₁ s₂ (ha z hz i hv) y

theorem next_core_test {S : Finset ι} (hl : 400 ≤ D₂) (hd : δ' ≤ 1/10)
    (ha : G.coreTests a ht' hg hr h s₁ v x) (hw : E'.withinSites S (s.nearSites v)) :
    Reliable (G.offerLaw ι) S (Guards.allowance s.size 7) (G.nextCoreTests a ht' hg hr h s₁ s₂ ha) := by
  unfold nextCoreTests
  refine Reliable.across (m := 6) _ _ ?_ (G.table_bound v x)
  intro z hz
  refine Reliable.all_indices (m := 5) _ ?_ (G.index_budget (s.width z))
  intro i
  exact Reliable.whenever _ fun hv =>
    (s.atIndex z i).finish_reliable a ht' s₁ s₂ hl hv (G.core_volume v) hw hd (ha z hz i hv)

def actual (x : Draw X s.turn.Ω) (y : ι → Bool) (b : s.Core) :=
  s₁.finalMass s₂ b.sites x y

def forbidden (x : Draw X s.turn.Ω) (y : ι → Bool) :=
  (G.firstGuard hg hr (turnCosts a h)).allSites x ∪ E'.allSites y

theorem covered (hl : 400 ≤ D₂) (hd : δ' ≤ 1/10)
    (hx : (independent G.law).mass x ≠ 0)
    (ha : ∀ v, G.coreTests a ht' hg hr h s₁ v x)
    (hb : ∀ v, G.nextCoreTests a ht' hg hr h s₁ s₂ (ha v) y)
    {q : Turn V} {z : s.turn.Ω} (hz : Sampling.record G.Z G.weight G.T q x = some z)
    (i : s.Index z) :
    (s.atIndex z i).Protected D₂ F₀ M ω t (G.forbidden a hg hr h (E' := E') x y)
      (G.actual a hg hr h s₁ s₂ x y (s.atIndex z i)) := by
  obtain ⟨v,hv⟩ := (s.atIndex z i).some_site
  have ht := G.found hx hz (i := i) hv (y := x) rfl
  exact (s.atIndex z i).protected_weights a ht' s₁ s₂ hv le_rfl hd hl
    (ha v z ht i hv) (hb v z ht i hv)


end Network
end Selection

end LinearCycles.Pieces
end
