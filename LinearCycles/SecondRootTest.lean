module

public import LinearCycles.OfferPolicy

/-! The second experiment starts from the actual closing weights. Its per-test failure estimate holds conditionally on every successful first draw, for either rule for counting surviving turns. -/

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
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
open Encounters
variable {s} {A : Finset (Place s.p × V)} {f : ∀ b : s.Core, b.words → ℝ}
  {I : Type} {U : Finset I} {z : I → V} {ω t M : ℝ}
variable {r : ℝ} (hf : ∀ b o, 0 ≤ f b o)
variable (a : s.Ready D₂ F₀) (ht' : MomentRate α M ω u C t)
  (hv : LinearVisits (walkMetric ht e s.p s.w) U z M) (hi : ∀ b o, f b o ≤ expTest v ω t U z b o)
namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1)
    {J₀ n : ℕ} {ρ δ : ℝ} {E : Experiment G.law V ρ δ s.size} {J : ℕ → Coordinate V}
    (s₁ : Stage E s.p J n F₀ D₂) (he : Exponents J₀ d D₂ F₀)
    (hd : δ ≤ 1/10) {x : Draw X s.turn.Ω}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {n' : ℕ} {ρ' δ' : ℝ} {E' : Experiment (G.offerLaw ι) V ρ' δ' s.size}
    {J' : ℕ → ι} (s₂ : Stage E' s.p J' n' F₀ D₂)
    (hd' : δ' ≤ 1/10) {y : ι → Bool}
variable {Z' : Type} [Fintype Z'] {idx : Z' → s.Keys v d}
  {H' : Events (G.offerLaw ι) Z'} {L : ℝ} (hl : Stage.linked (G.firstEvents v d) H' x idx L)
  (hm : 0 ≤ L) (hn : L ≤ (s.size:ℝ)^100)
  (hp : s₁.firstPassed (G.firstEvents v d) (charge v d D₂ hf) J₀ x)

def secondBad (x : Draw X s.turn.Ω) (H' : Events (G.offerLaw ι) Z')
    (idx : Z' → s.Keys v d) (A : Finset (Place s.p × V)) :=
  s₂.badSum ((s.families a.sites v d).reindex idx) H'
    (s₁.incoming (charge v d D₂ hf) x idx) s₁.incoming_charge d J₀ A

include a ht' hv hi hg hl hm hn hp

theorem last_bound (hq : s₂.firstPassed H' (s₁.incoming (charge v d D₂ hf) x idx) J₀ y)
    (A : Finset (Place s.p × V)) :
    s₂.observed H' (s₁.incoming (charge v d D₂ hf) x idx) y A ≤ (s.size:ℝ)^110/2 :=
  s₁.incoming_upper s₂ (G.firstEvents v d) H' hl hm hn
    (G.opening_bound hf a ht' hv hi hg d) hp hq A

include he hd'
theorem second_risk (A : Finset (Place s.p × V)) :
    (Law.independent (G.offerLaw ι)).prob (G.secondBad hf a s₁ s₂ x H' idx (J₀ := J₀) A) ≤
      exp (-((s.size:ℝ)^20)) :=
  s₂.sum_risk ((s.families a.sites v d).reindex idx) H'
    (s₁.incoming (charge v d D₂ hf) x idx) s₁.incoming_charge hd'
    (s₁.incoming_enough (G.firstEvents v d) H' hl hm hn
      (G.opening_bound hf a ht' hv hi hg d) hp) he A

theorem second_ok (hs : Stage.partners H' J' n' s.size y)
    (hx : ∀ k : s.Keys v d, s₁.passed (start_rows hf a ht' hv hi k).toStarts.ready x)
    (hy : ∀ k : s.Keys v d, s₂.passed
      (s₁.after_ready (start_rows hf a ht' hv hi k).toStarts (hx k)) y)
    (hb : ∀ A, ¬ G.secondBad hf a s₁ s₂ x H' idx (J₀ := J₀) A y) :
    s₂.firstPassed H' (s₁.incoming (charge v d D₂ hf) x idx) J₀ y :=
  s₁.second_test s₂ (G.firstEvents v d) H' (s.families a.sites v d) he
    (start_rows hf a ht' hv hi) hx hy hd' (G.opening_bound hf a ht' hv hi hg d)
    hl hm hn hp hs hb

end Network
end Selection

end LinearCycles.Pieces
end
