module

public import LinearCycles.NetworkMoment
public import LinearCycles.SpareWeight

/-! The fixed turns have enough room in the marked bound to absorb the factor two from the omitted comparison sites. -/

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

include a ht' hv hi hg hs

theorem double_moment (hp : s₁.firstPassed (G.firstEvents v d) (charge v d D₂ hf) J₀ x)
    (hq : s₂.firstPassed (G.undivided ι out v d)
      (s₁.incoming (charge v d D₂ hf) x id) J₀ y)
    {S : Finset V} (hS : S.card ≤ s.size^F₀) :
    ∑ k : s.Keys v d, ∑ o, s₁.finalMass s₂ (s.lists v d k) x y o * f (s.coreOf v d k) o *
      (2 * survives out k) *
      exp (bonus s.size * ((visitsIn (s.lists v d k).slots ((s.lists v d k).visit o) S).card:ℝ)) ≤
        4*(s.size:ℝ)^110 := by
  have hl := G.fixed_transfer out (ι := ι) hs v d
  let H := G.undivided ι out v d
  let H' : Events (G.offerLaw ι) (s.Keys v d) :=
    { H with
      value := fun k y => 2 * H.value k y
      localize := fun k y z h => congrArg ((2:ℝ) * ·) (H.localize k y z h)
      nonneg := fun k y => mul_nonneg (by norm_num) (H.nonneg k y) }
  have hm : 0 ≤ degreeScale s.size := by unfold degreeScale; positivity
  have hu (A : Finset (Place s.p × V)) :
      s₂.observed H' (s₁.incoming (charge v d D₂ hf) x id) y A ≤ (s.size:ℝ)^110/2 := by
    have hq' := (hq A).trans (s₁.incoming_price (G.firstEvents v d) H hl hm hp A)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hq' (by norm_num : (0:ℝ) ≤ 2)).trans
      (Stage.twice_price G.scales.large (G.opening_bound hf a ht' hv hi hg d A) hm le_rfl))
    unfold Stage.observed
    rw [Finset.mul_sum]
    exact sum_le_sum fun _ _ => (mul_left_comm _ (2:ℝ) _).le
  have hh := s.families a.sites v d
  refine s₁.aggregate_joint s₂ H'
    (fun k => hf (s.coreOf v d k)) (c := fun k => 2 * survives out k) (idx := id)
    (fun k => H'.nonneg k y) ?_ hu
    (s.core_prepared a.sites) hh.size hh.inside a.last hS
  intro k
  rw [one_mul,Stage.fiberWeight,Finset.sum_filter,sum_eq_single k]
  · simp [H',H,undivided,fixed,survives]
  · intro k' _ hne
    simp [hne]
  simp

end Network
end Selection

end LinearCycles.Pieces
end
