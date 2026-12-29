module

public import LinearCycles.CoreComparison
public import LinearCycles.ConditionalBonus
public import LinearCycles.ActualBounds
public import LinearCycles.LiveBound

/-! The first and second tests for a single core, including every local comparison with repetitions. The second test uses the prices delivered by the first. -/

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
open Sites
abbrev localLists (s : Selection ht e α ε C B u) (M : ℝ) (v : V) :=
  comparisons (walkMetric ht e s.p s.w) M s.size (s.nearSites v)

theorem local_visits {A : Finset (ℕ × V)} (ha : A ∈ s.localLists M v) :
    LinearVisits (walkMetric ht e s.p s.w) A Prod.snd M := (mem_filter.mp ha).2

namespace Core
variable (b : s.Core)


include a in
theorem prepared : b.sites.Prepared (s.p.radius+3) D₂ s.size :=
  b.block.prepared (s.live _) a.sites (s.length_le _) b.frame

include a in
theorem initial : Starts F₀ (actualStart b.sites s.size D₂) :=
  b.block.actual_start (s.live _) b.bounds a.marks a.sites (s.length_le _) b.frame

include a ht' hv in
theorem initial_gain : Starts F₀ (Stage.gained b.sites s.size D₂
    (w := b.bonus ω t U z) (fun _ => (exp_pos _).le)) :=
  b.block.gain_start (s.live _) ht' hv b.bounds a.marks a.sites (s.length_le _) b.frame

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {Ω₁ : ι₁ → Type} {Ω₂ : ι₂ → Type} [∀ i, Fintype (Ω₁ i)] [∀ i, Fintype (Ω₂ i)]
    {P₁ : ∀ i, Law (Ω₁ i)} {P₂ : ∀ i, Law (Ω₂ i)} {ρ₁ δ₁ ρ₂ δ₂ : ℝ}
    {E₁ : Experiment P₁ V ρ₁ δ₁ s.size} {E₂ : Experiment P₂ V ρ₂ δ₂ s.size}
    {J₁ : ℕ → ι₁} {J₂ : ℕ → ι₂} {n₁ n₂ : ℕ} {x : ∀ i, Ω₁ i} {y : ∀ i, Ω₂ i}
    (s₁ : Stage E₁ s.p J₁ n₁ F₀ D₂) (s₂ : Stage E₂ s.p J₂ n₂ F₀ D₂)

def beginTest (v : V) (x : ∀ i, Ω₁ i) :=
  s₁.Success (b.initial a).ready x ∧ ∀ A, ∀ ha : A ∈ s.localLists M v,
    s₁.passed (b.initial_gain a ht' (local_visits ha)).ready x

def finishTest (hx : b.beginTest a ht' s₁ v x) (y : ∀ i, Ω₂ i) :=
  s₂.Success (s₁.actual_ready (b.initial a) hx.1) y ∧
    ∀ A, ∀ ha : A ∈ s.localLists M v,
      s₂.passed (s₁.after_ready (b.initial_gain a ht' (local_visits ha)) (hx.2 A ha)) y

variable (hl : 400 ≤ D₂) (hb : b.sites.site v ≠ 0)
    (hm : ((s.nearSites v).card:ℝ) ≤ exp ((s.size:ℝ)^10))
include hl hb hm

theorem begin_reliable {S : Finset ι₁} (hw : E₁.withinSites S (s.nearSites v)) (hd : δ₁ ≤ 1/10) :
    Reliable P₁ S (Guards.allowance s.size 5) (b.beginTest a ht' s₁ v) := by
  have hh := b.housed hb
  refine Reliable.combine s₁.one
    (s₁.successful _ (actual_carried _ _ _) hh hw hm hd hl (b.prepared a)) ?_
  refine Reliable.lower (Reliable.across (m := 1) _ _ ?_
    (comparison_count (W := walkMetric ht e s.p s.w) (M := M) s₁.scale.large hm)) (by decide)
  intro A ha
  exact s₁.pass_test _ (rooted_carried (f := b.bonus ω t A Prod.snd) (fun _ => (exp_pos _).le)) hh hw hm

theorem finish_reliable {S : Finset ι₂} (hw : E₂.withinSites S (s.nearSites v)) (hd : δ₂ ≤ 1/10)
    (hx : b.beginTest a ht' s₁ v x) :
    Reliable P₂ S (Guards.allowance s.size 5) (b.finishTest a ht' s₁ s₂ hx) := by
  have hh := b.housed hb
  refine Reliable.combine s₂.one
    (s₂.successful _ ((actual_carried _ _ _).after s₁ x) hh hw hm hd hl (b.prepared a)) ?_
  refine Reliable.lower (Reliable.across (m := 1) _ _ ?_
    (comparison_count (W := walkMetric ht e s.p s.w) (M := M) s₂.scale.large hm)) (by decide)
  intro A ha
  exact s₂.pass_test _ ((rooted_carried (f := b.bonus ω t A Prod.snd) (fun _ => (exp_pos _).le)).after s₁ x) hh hw hm

end Core
end Selection

end LinearCycles.Pieces
end
