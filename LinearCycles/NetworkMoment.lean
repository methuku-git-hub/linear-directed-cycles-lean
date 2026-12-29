module

public import LinearCycles.SecondRootTest

/-! The undivided test gives the joint exponential moment for all strong-root occurrences in surviving turns. It uses the same post-deletion weights for every small set. -/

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
variable (out : Turn V → Option s.turn.Ω) (allow : ι → Finset (Turn V))
  (hs : G.retained x out)

def survives (out : Turn V → Option s.turn.Ω) (k : s.Keys v d) : ℝ :=
  if out k.1 = some k.2.1 then 1 else 0

include a ht' hv hi hg hs

theorem rooted_moment (hp : s₁.firstPassed (G.firstEvents v d) (charge v d D₂ hf) J₀ x)
    (hq : s₂.firstPassed (G.undivided ι out v d)
      (s₁.incoming (charge v d D₂ hf) x id) J₀ y)
    {S : Finset V} (hS : S.card ≤ s.size^F₀) :
    ∑ k : s.Keys v d, ∑ o, s₁.finalMass s₂ (s.lists v d k) x y o * f (s.coreOf v d k) o *
      survives out k *
      exp (bonus s.size * ((visitsIn (s.lists v d k).slots ((s.lists v d k).visit o) S).card:ℝ)) ≤
        4*(s.size:ℝ)^110 := by
  have hl := G.fixed_transfer out (ι := ι) hs v d
  have hu := G.last_bound hf a ht' hv hi hg s₁ s₂ hl (by unfold degreeScale; positivity) le_rfl hp hq
  have hh := s.families a.sites v d
  refine s₁.aggregate_joint s₂ (G.undivided ι out v d)
    (fun k => hf (s.coreOf v d k)) (c := survives out) (idx := id)
    (fun k => (G.undivided ι out v d).nonneg k y) ?_ hu
    (s.core_prepared a.sites) hh.size hh.inside a.last hS
  intro k
  rw [one_mul,Stage.fiberWeight,Finset.sum_filter,sum_eq_single k]
  · simp [undivided,fixed,survives]
  · intro k' _ hne
    simp [hne]
  simp

end Network
end Selection

end LinearCycles.Pieces
end
