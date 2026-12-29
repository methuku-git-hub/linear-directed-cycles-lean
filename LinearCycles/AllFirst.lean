module

public import LinearCycles.TableFamilies
public import LinearCycles.LaterTests

/-! One event at each vertex controls all cores through that vertex, all local comparison lists and all possible second sites. The small-set estimate will be deterministic. -/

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
theorem no_visits (s : Selection ht e α ε C B u) (hm : 0 ≤ M) :
    LinearVisits (walkMetric ht e s.p s.w) (∅ : Finset Unit) (fun _ => e) M := by
  intro v t ht
  simpa using mul_nonneg hm (zero_le_one.trans ht)

theorem exponents_large {J₀ : ℕ} (he : Exponents J₀ d D₂ F₀) : 400 ≤ D₂ := by
  have := he.first
  have := he.second
  omega

namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1)

    (hr : ReserveScale s.size) (h : StampScale s.p.radius s.size)
    {J₀ n : ℕ} {J : ℕ → Coordinate V}
    (s₁ : Stage (G.firstGuard hg hr (turnCosts a h)) s.p J n F₀ D₂)
    (he : Exponents J₀ d D₂ F₀)
    {x : Draw X s.turn.Ω}

def allFirst (d J₀ : ℕ) (v : V) (x : Draw X s.turn.Ω) :=
  G.coreTests a ht' hg hr h s₁ v x ∧
  (∀ A, ∀ ha : A ∈ s.localLists M v, G.initialTests (expTest_nn v ω t A Prod.snd)
    a ht' (local_visits ha) (fun _ _ => le_rfl) hg hr h s₁ d J₀ x) ∧
  ∀ w ∈ s.nearSites v, G.initialTests (pairTest_nn v w) a ht' (s.no_visits ht'.nonneg)
    (pair_le_exp ht'.pos.le v w ω ∅ (fun _ : Unit => e)) hg hr h s₁ d J₀ x

include he in
theorem all_first (v : V) :
    Reliable G.law (s.nearCoords v) (Guards.allowance s.size 8)
      (G.allFirst a ht' hg hr h s₁ d J₀ v) := by
  refine Reliable.combine G.scales.one (G.core_test a ht' hg hr h s₁ (exponents_large he) v)
    (Reliable.lower (Reliable.combine (m := 5) G.scales.one ?_ ?_) (by decide))
  · refine Reliable.across (m := 4) (s.localLists M v) _ ?_
      (comparison_count G.scales.large (G.core_volume v))
    intro A ha
    exact G.initial_test (expTest_nn v ω t A Prod.snd) a ht' (local_visits ha) (fun _ _ => le_rfl)
      hg hr h s₁ he
  refine Reliable.across (m := 4) (s.nearSites v) _ ?_
    ((G.core_volume v).trans (exp_le_exp.mpr (pow_le_pow_right₀ G.scales.one (by decide))))
  intro w _
  exact G.initial_test (pairTest_nn v w) a ht' (s.no_visits ht'.nonneg)
    (pair_le_exp ht'.pos.le v w ω ∅ (fun _ : Unit => e)) hg hr h s₁ he



end Network
end Selection

end LinearCycles.Pieces
end
