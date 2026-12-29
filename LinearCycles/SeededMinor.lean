module

public import LinearCycles.RootLocale
public import LinearCycles.SeedChoice
public import LinearCycles.IdleDisclosures

/-! During seed exposures the starting bound suffices. At every later step only rows of the revealed seed table need the individual stopped estimates. -/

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

def rowKey (v : V) (d : ℕ) (r : s.turn.Ω) (i : s.Row v d r) : s.Keys v d :=
  (((v,v),(v,v)),⟨r,i⟩)

def rowPass (d : ℕ) (r : s.turn.Ω) (i : s.Row v d r) (x : Draw X s.turn.Ω) :=
  (s.atRow v d r i).sites.site v ≠ 0 →
    s₁.passed (start_rows hf a ht' hv hi (rowKey v d r i)).toStarts.ready x

def entries (d : ℕ) := byTable v (G.rowPass hf a ht' hv hi hg hr h s₁ d)

variable (hs : G.entries hf a ht' hv hi hg hr h s₁ d x)
include hs

theorem row_passed (k : s.Keys v d) (hk : k.2.1 ∈ s.tableAt v x)
    (hl : (s.lists v d k).site v ≠ 0) :
    s₁.passed (start_rows hf a ht' hv hi k).toStarts.ready x :=
  hs k.2.1 hk k.2.2 hl

include he in
theorem seeded_minor (ho : rightBlock J) :
    Stage.liveMinor (G.firstGuard hg hr (turnCosts a h)) J n F₀ d
      (G.firstEvents v d) (charge v d D₂ hf) x := by
  intro j hj A k hk
  rcases ho j with hu|hu
  · refine s₁.idle_strong (start_rows hf a ht' hv hi k) he ?_
    intro i hi' w
    obtain ⟨q,rfl⟩ := hu i hi'
    rfl
  by_cases hl : (s.lists v d k).site v ≠ 0
  · obtain ⟨y,hy,hy',hy''⟩ := hk
    have hh := G.found hy (G.event_occurs hy'') (i := k.2.2.val) hl
      (y := x) (hy' _ (hu k.1))
    exact s₁.first_strong he (start_rows hf a ht' hv hi k)
      (G.row_passed hf a ht' hv hi hg hr h s₁ hs k hh hl) hj.le A
  have hz (o : (s.coreOf v d k).words) : (charge v d D₂ hf k o).value A = 0 :=
    le_antisymm (le_of_not_gt fun hp => hl (root_site hf hi hp)) ((charge v d D₂ hf k o).nonneg _)
  rw [Stage.zero_current hz]
  unfold strongCost Sites.cutoff
  positivity


end Network
end Selection

end LinearCycles.Pieces
end
