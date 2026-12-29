module

public import LinearCycles.SeedRange
public import LinearCycles.FamilyLocale
public import LinearCycles.FirstRootTest

/-! Every positive rooted price forces a genuine visit to the root. For the sampled sum this also restricts the observable to the seed and arc coordinates near that root. -/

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
open Law Region
open Encounters
variable {s} {A : Finset (Place s.p × V)} {f : ∀ b : s.Core, b.words → ℝ}
  {I : Type} {U : Finset I} {z : I → V} {ω t M : ℝ}
  (hf : ∀ b o, 0 ≤ f b o) (hi : ∀ b o, f b o ≤ expTest v ω t U z b o)
  {k : s.Keys v d} {o : (s.coreOf v d k).words}

include hi in
theorem root_site (hp : 0 < (charge v d D₂ hf k o).value A) :
    (s.lists v d k).site v ≠ 0 := by
  let b := s.coreOf v d k
  have hc : Carried (charge v d D₂ hf k) := rooted_carried _
  have hm := hc o A hp
  apply site_nonzero hm
  by_contra hh
  have hz : b.hit v o = 0 := ite_eq_right hh
  have hu : f b o ≤ 0 := by simpa [expTest,hz] using hi b o
  have he := le_antisymm hu (hf b o)
  change 0 < (rootedPrices b.sites (rooted b.sites v s.size) s.size D₂ (hf b) o).value A at hp
  simp [rootedPrices,beginPrices,Prices.initial,he] at hp

namespace Network
variable (G : s.Network γ γ₀ τ ξ)
    {n : ℕ} {ρ δ : ℝ} {E : Experiment G.law V ρ δ s.size} {J : ℕ → Coordinate V}
    (s₁ : Stage E s.p J n F₀ D₂)
    (a : s.Ready D₂ F₀)
    (he : E.withinSites (s.nearCoords v) (s.nearSites v))

theorem event_occurs {x : Draw X s.turn.Ω} (hx : (G.firstEvents v d).value k x ≠ 0) :
    Sampling.record G.Z G.weight G.T k.1 x = some k.2.1 := by
  by_contra hh
  exact hx (ite_eq_right hh)

include hi he in
theorem roots_local (d : ℕ) :
    (s₁.collection (s.families a.sites v d) (G.firstEvents v d) (charge v d D₂ hf)
      (one_le_exp_iff.mpr (by norm_num))).Local (s.nearCoords v) (s.nearSites v) := by
  refine ⟨?_,?_,he⟩
  · rintro ⟨k,o⟩ ⟨⟨A,ha⟩,_⟩ i hi'
    have hs := root_site hf hi (k := k) (o := o) (D₂ := D₂) (A := A) ha
    have hc : Carried (charge v d D₂ hf k) := rooted_carried _
    exact ((s.coreOf v d k).housed hs).seen (hc o A ha)
      ((s.lists v d k).inside ((s.families a.sites v d).active k o hi'))
  rintro ⟨k,o⟩ ⟨⟨A,ha⟩,x,hx,hk⟩ u y _ _ hu
  have hs := root_site hf hi (k := k) (o := o) (D₂ := D₂) (A := A) ha
  have hz := G.event_occurs (k := k) hk
  have hh := G.seed_location hx hz (i := k.2.2.val) hs
  exact (G.firstEvents v d).localize k u y (fun i hi => hu i (hh hi))


end Network
end Selection

end LinearCycles.Pieces
end
