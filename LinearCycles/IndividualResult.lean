module

public import LinearCycles.SingleCoreTests
public import LinearCycles.SpareWeight
public import LinearCycles.ExperimentOrder

/-! Per-family estimates for the same final weights, uniformly over all comparison lists and small sets. The lower bound leaves room for deleting middle-site conflicts after the tour is chosen. -/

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
namespace Core
variable (b : s.Core)


def smallFactor (S : Finset V) (o : b.words) :=
  exp (Guards.bonus s.size * ((visitsIn b.sites.slots (b.sites.visit o) S).card:ℝ))

structure Protected (D₂ F₀ : ℕ) (M ω t : ℝ) (Z : Finset V) (w : b.words → ℝ) : Prop where
  nonneg : ∀ o, 0 ≤ w o
  lower : 9993/10000 ≤ ∑ o, w o
  upper : ∑ o, w o ≤ 1001/1000
  start : ∀ o, 0 < w o → 0 < b.sites.start s.size D₂ o
  avoid : ∀ o, 0 < w o → ∀ i ∈ b.sites.slots, b.sites.bulk s.size D₂ (b.sites.visit o i) →
    b.sites.visit o i ∉ Z
  site : ∀ v, (∑ o, if visits b.sites v o then w o else 0) ≤
    2*max (b.sites.site v) (cutoff s.size D₂)
  moment : ∀ {I : Type} {U : Finset I} {z : I → V},
    LinearVisits (walkMetric ht e s.p s.w) U z M → U.card ≤ s.size^2 →
    ∀ S : Finset V, S.card ≤ s.size^F₀ →
      (∑ o, w o * b.bonus ω (2*momentSlope ω t) U z o * b.smallFactor S o) ≤ 4*(s.size:ℝ)^110

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {Ω₁ : ι₁ → Type} {Ω₂ : ι₂ → Type} [∀ i, Fintype (Ω₁ i)] [∀ i, Fintype (Ω₂ i)]
    {P₁ : ∀ i, Law (Ω₁ i)} {P₂ : ∀ i, Law (Ω₂ i)} {ρ₁ δ₁ ρ₂ δ₂ : ℝ}
    {E₁ : Experiment P₁ V ρ₁ δ₁ s.size} {E₂ : Experiment P₂ V ρ₂ δ₂ s.size}
    {J₁ : ℕ → ι₁} {J₂ : ℕ → ι₂} {n₁ n₂ : ℕ} {x : ∀ i, Ω₁ i} {y : ∀ i, Ω₂ i}
    (s₁ : Stage E₁ s.p J₁ n₁ F₀ D₂) (s₂ : Stage E₂ s.p J₂ n₂ F₀ D₂)

theorem protected_weights (hb : b.sites.site v ≠ 0)
    (hd : δ₁ ≤ 1/10) (hd' : δ₂ ≤ 1/10) (hl : 400 ≤ D₂)
    (hx : b.beginTest a ht' s₁ v x) (hy : b.finishTest a ht' s₁ s₂ hx y) :
    b.Protected D₂ F₀ M ω t (E₁.allSites x ∪ E₂.allSites y) (s₁.finalMass s₂ b.sites x y) := by
  have hp := b.prepared a
  have h₀ := b.initial a
  have h₁ := s₁.final_total s₂ h₀ hx.1 hy.1 hd hd' hl hp a.last
  refine ⟨s₁.final_nn s₂ _ _ _,?_,h₁.2,fun o ho => (s₁.final_avoids s₂ ho).1,?_,
    s₁.final_sites s₂ h₀ hx.1 hy.1 (by omega),?_⟩
  · linarith only [s₁.final_lower s₂ h₀ hx.1 hy.1 hd hd' (by omega) hp,
      a.last.end_bound hl s₁.site,a.last.end_bound hl s₂.site,
      a.last.negligible (by omega : 1 ≤ 2*D₂-3),a.last.negligible (by omega : 1 ≤ 3*D₂)]
  · intro o ho i hi hi' hm
    obtain ⟨h₁,h₂⟩ := (s₁.final_avoids s₂ ho).2 i hi hi'
    rcases mem_union.mp hm with hm|hm
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hm
      exact h₁ j hj
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hm
    exact h₂ j hj
  intro I U z hv hu S hS
  obtain ⟨A,ha,he⟩ := local_bonus a ht' hv hu v
  refine le_trans ?_ (s₁.family_twice s₂ hp a.last (fun _ => (exp_pos _).le)
    (b.initial_gain a ht' (local_visits ha)) (hx.2 A ha) (hy.2 A ha) hS)
  refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hn := s₁.final_nn s₂ b.sites x y o
  rcases hn.eq_or_lt with hz|hz
  · simp only [← hz,zero_mul,mul_zero,le_refl]
  have ho := ((s₁.final_avoids s₂ hz).1.trans_le (b.sites.start_le _ _ o).2).ne'
  exact (mul_le_mul_of_nonneg_left (he b hb o ho) hn).trans_eq (mul_left_comm _ (2:ℝ) _)

end Core
end Selection

end LinearCycles.Pieces
end
