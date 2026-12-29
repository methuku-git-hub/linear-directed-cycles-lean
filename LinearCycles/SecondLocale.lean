module

public import LinearCycles.SeededNext

/-! The local support of the second stopped sum depends on the sites of the first lists and the coordinates of the events with positive probability at the root. -/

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
variable {Z' : Type} [Fintype Z'] {idx : Z' → s.Keys v d}
  {H' : Events (G.offerLaw ι) Z'} {L : ℝ} (hl : Stage.linked (G.firstEvents v d) H' x idx L)

def localized (v : V) (d : ℕ) (H' : Events (G.offerLaw ι) Z')
    (idx : Z' → s.Keys v d) (S : Finset ι) :=
  ∀ l y, (independent (G.offerLaw ι)).mass y ≠ 0 → H'.value l y ≠ 0 →
    (s.lists v d (idx l)).site v ≠ 0 → H'.coords l ⊆ S

include hi in
omit [Fintype Z'] in
theorem later_local {S : Finset ι} (he : E'.withinSites S (s.nearSites v))
    (hc : G.localized v d H' idx S) :
    (s₂.collection ((s.families a.sites v d).reindex idx) H'
      (s₁.incoming (charge v d D₂ hf) x idx) s₁.incoming_charge).Local S (s.nearSites v) := by
  have hv (l : Z') (o : (s.coreOf v d (idx l)).words) (A : Finset (Place s.p × V))
      (hp : 0 < (s₁.incoming (charge v d D₂ hf) x idx l o).value A) :
      (s.lists v d (idx l)).site v ≠ 0 := by
    refine root_site hf hi (k := idx l) (o := o) (D₂ := D₂) (A := A) ?_
    by_contra! hh
    have hz := le_antisymm hh ((charge v d D₂ hf (idx l) o).nonneg A)
    simp [Stage.incoming,Stage.after,Stage.deliver,Prices.pass,Prices.adjusted,Law.weight,hz] at hp
  refine ⟨?_,?_,he⟩
  · rintro ⟨l,o⟩ ⟨⟨A,ha⟩,_⟩ i hi'
    have hs := hv l o A ha
    have hu : Carried (charge v d D₂ hf (idx l)) := rooted_carried _
    exact ((s.coreOf v d (idx l)).housed hs).seen (hu.after s₁ x o A ha)
      ((s.lists v d (idx l)).inside ((s.families a.sites v d).active _ _ hi'))
  rintro ⟨l,o⟩ ⟨⟨A,ha⟩,y,hy,hk⟩ u w _ _ hu
  exact H'.localize l u w (fun i hi => hu i (hc l y hy hk (hv l o A ha) hi))

theorem fixed_local (out : Turn V → Option s.turn.Ω) (S : Finset ι) (v : V) (d : ℕ) :
    G.localized v d (G.undivided ι out v d) id S :=
  fun _ _ _ _ _ => empty_subset _


end Network
end Selection

end LinearCycles.Pieces
end
