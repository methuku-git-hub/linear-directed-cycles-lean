module

public import LinearCycles.RowTests
public import LinearCycles.FirstRootTest

/-! At one root and for one observable combine every seeded individual test with every marked aggregate test. The degree bound is needed only after choosing the draw. -/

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

def initialTests (d J₀ : ℕ) (x : Draw X s.turn.Ω) :=
  G.entries hf a ht' hv hi hg hr h s₁ d x ∧
  ∀ A, ¬G.firstBad hf a s₁ (v := v) (d := d) (J₀ := J₀) A x

include he in
theorem initial_test :
    Reliable G.law (s.nearCoords v) (Guards.allowance s.size 4)
      (G.initialTests hf a ht' hv hi hg hr h s₁ d J₀) := by
  refine Reliable.combine G.scales.one (G.entries_test hf a ht' hv hi hg hr h s₁ d)
    (Reliable.lower ?_ (by decide : 1 ≤ 3))
  have h₀ : (G.firstGuard hg hr (turnCosts a h)).withinSites (s.nearCoords v) (s.nearSites v) :=
    fun x hx i w hw hi => (mem_filter.mp (G.arc_window hg hr a h v x hx i w hw hi)).1
  exact s₁.sum_test _ _ _ _ le_rfl (Stage.fits _ a.last.large
    (G.opening_bound hf a ht' hv hi hg d) J₀) he
    (G.roots_local hf hi s₁ a h₀ d) (G.core_volume v)

include he in
theorem initial_pass (ho : rightBlock J) (hx : (independent G.law).mass x ≠ 0)
    (hd : sparse G.Z (degreeScale s.size) x)
    (hs : G.initialTests hf a ht' hv hi hg hr h s₁ d J₀ x) :
    s₁.firstPassed (G.firstEvents v d) (charge v d D₂ hf) J₀ x :=
  s₁.live_sum_bound (s.families a.sites v d) _ _ (one_le_exp_iff.mpr (by norm_num))
    le_rfl (Stage.fits _ a.last.large (G.opening_bound hf a ht' hv hi hg d) J₀)
    hx (G.partners v d hd J n) (G.seeded_minor hf a ht' hv hi hg hr h s₁ he hs.1 ho) hs.2



end Network
end Selection

end LinearCycles.Pieces
end
