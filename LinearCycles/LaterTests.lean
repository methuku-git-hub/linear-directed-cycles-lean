module

public import LinearCycles.FirstTests
public import LinearCycles.SecondLocale
public import LinearCycles.SecondRootTest

/-! Conditional on the first draw, test every live entry of its table and the aggregate over a linked family. Both the fixed and the offered turns fit this statement. -/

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
variable {r : ℝ} (hf : ∀ b o, 0 ≤ f b o)
variable (a : s.Ready D₂ F₀) (ht' : MomentRate α M ω u C t)
  (hv : LinearVisits (walkMetric ht e s.p s.w) U z M) (hi : ∀ b o, f b o ≤ expTest v ω t U z b o)
namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1)

    (hr : ReserveScale s.size) (h : StampScale s.p.radius s.size)
    {J₀ n : ℕ} {J : ℕ → Coordinate V}
    (s₁ : Stage (G.firstGuard hg hr (turnCosts a h)) s.p J n F₀ D₂)
    (he : Exponents J₀ d D₂ F₀)
    {x : Draw X s.turn.Ω}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {n' : ℕ} {ρ' δ' : ℝ} {E' : Experiment (G.offerLaw ι) V ρ' δ' s.size}
    {J' : ℕ → ι} (s₂ : Stage E' s.p J' n' F₀ D₂) {y : ι → Bool}
    (hs : G.initialTests hf a ht' hv hi hg hr h s₁ d J₀ x)
variable {Z' : Type} [Fintype Z'] {idx : Z' → s.Keys v d}
  {H' : Events (G.offerLaw ι) Z'} {L : ℝ} (hl : Stage.linked (G.firstEvents v d) H' x idx L)
  (hm : 0 ≤ L) (hn : L ≤ (s.size:ℝ)^100)
  (hp : s₁.firstPassed (G.firstEvents v d) (charge v d D₂ hf) J₀ x)
  (hd' : δ' ≤ 1/10)

def laterTests (H' : Events (G.offerLaw ι) Z') (idx : Z' → s.Keys v d) (y : ι → Bool) :=
  G.nextEntries hf a ht' hv hi hg hr h s₁ s₂ hs.1 y ∧
  ∀ A, ¬G.secondBad hf a s₁ s₂ x H' idx (J₀ := J₀) A y

include he hl hm hn hp hd'

theorem later_test {S : Finset ι} (hw : E'.withinSites S (s.nearSites v))
    (hc : G.localized v d H' idx S) :
    Reliable (G.offerLaw ι) S (Guards.allowance s.size 4)
      (G.laterTests hf a ht' hv hi hg hr h s₁ s₂ hs H' idx) := by
  refine Reliable.combine G.scales.one (G.next_entries_test hf a ht' hv hi hg hr h s₁ s₂ hs.1 hw)
    (Reliable.lower ?_ (by decide : 1 ≤ 3))
  exact s₂.sum_test _ _ _ _ hd' (s₁.incoming_enough (G.firstEvents v d) H' hl hm hn
    (G.opening_bound hf a ht' hv hi hg d) hp) he
    (G.later_local hf a hi hg hr h s₁ s₂ hw hc) (G.core_volume v)

theorem later_pass (hx : (independent G.law).mass x ≠ 0)
    (hy : (independent (G.offerLaw ι)).mass y ≠ 0)
    (hf' : Stage.partners H' J' n' s.size y)
    (hb : G.laterTests hf a ht' hv hi hg hr h s₁ s₂ hs H' idx y) :
    s₂.firstPassed H' (s₁.incoming (charge v d D₂ hf) x idx) J₀ y :=
  s₂.live_sum_bound ((s.families a.sites v d).reindex idx) _ _ s₁.incoming_charge hd'
    (s₁.incoming_enough (G.firstEvents v d) H' hl hm hn
      (G.opening_bound hf a ht' hv hi hg d) hp)
    hy hf' (G.next_minor hf a ht' hv hi hg hr h s₁ he s₂ hs.1 hl hx hb.1) hb.2



end Network
end Selection

end LinearCycles.Pieces
end
