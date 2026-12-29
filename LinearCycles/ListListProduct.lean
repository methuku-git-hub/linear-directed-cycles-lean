module

public import LinearCycles.RecursiveComparison

/-! The ordered intersection statistic controls the product of two full list tallies. The additive error is at most the trial probability times the inverse 200th power of the size parameter. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}
variable {x : Proposals Ω} {R U : Retained V}
    {r : Key V → ℝ} {Z' : V × V → ℕ → ℝ}
    {β : Key V}
variable {P : Law (Proposals Ω)} {Y : Proposals Ω → V × V → ℕ → ℝ}
  {F : Proposals Ω → Key V → ℝ}
  {B' : Board V} {H : Finset (I × I)} {t : State I V Ω} {f : ∀ i, Ω i}
variable {A C u : ℝ} {J : Finset (V × V)} {E : Finset V}
open Pieces (psi)
variable {G : Key V → Proposals Ω → ℝ} {m : Proposals Ω → ℝ}
    {Λ : ∀ i, Law (Option (Ω i))}
    {j₀ : Key V}
variable {l J₀ H₀ w₀ : ℕ} {ι κ : Key V}
variable {b₁ b₂ : Key V → V → ℝ} {H₁ H₂ : Item Ω → Retained V}
    {r₁ : Item Ω → ℝ}
variable {j₁ j₂ : Key V} {Y₁ : Finset (Key V)} {c₁ : Key V → ℝ}
    {g₁ : V → ℝ} {s₀ n₀ : ℕ}
variable {Q : Item Ω → Retained V} {v₀ : V} {t₀ : ℝ}
variable {ℓ : ℕ}
open Filter
variable [Fintype V]
variable {g₂ : V → ℝ} {x₀ y₀ : V}
variable {q' : Item Ω}


def pairFactor (A : ℝ) := (1+A)*interactionFactor A

theorem pairFactor_nn (ha : 2 ≤ A) : 0 ≤ pairFactor A :=
  mul_nonneg (by linarith) (zero_le_one.trans (interaction_large ha))

namespace Interactive
variable (hi : S.Interactive D B W Λ A N p θ)
include hi

theorem common_lists (q q' : Item Ω) :
    D.commonImpact Λ (S.listVector D B W q) (S.listVector D B W q') ≤
      pairFactor A * θ * S.interaction D N q q' + (N:ℝ)^2 * (p * trialRate N 1000) := by
  let w := fun v => interactionFactor A * θ * S.siteCost D N q v
  let K := pairKernel Λ D.offeredFlag D.offeredFlag
  have hh := zero_le_one.trans (interaction_large hi.geo.growth.large)
  have hp := hi.intensity
  have hw (v) : 0 ≤ w v := mul_nonneg (mul_nonneg hh hp) (S.siteCost_nn _ _ _ _)
  have he : 0 ≤ p * trialRate N 1000 := by
    have := hp.trans hi.rate
    unfold trialRate
    positivity
  rw [← D.pairCost_offered,list_sources S D B W q',pairCost_sum_right]
  refine (hi.toPrepared.source_sum (f := pairCost K (S.listVector D B W q)) hw he ?_ q').trans_eq ?_
  · intro g y h hb
    dsimp only [K]
    rw [D.pairCost_offered]
    exact (hi.common_vector hb q).trans_eq (by unfold w; ring)
  unfold pairFactor interaction w
  rw [← Finset.mul_sum]
  ring

theorem tally_lists (q q' : Item Ω) :
    (independent Λ).mean (fun x => D.tally (independent Λ) (S.listVector D B W q) x *
      D.tally (independent Λ) (S.listVector D B W q') x) ≤
      pairFactor A * θ * S.interaction D N q q' + p * trialRate N 200 := by
  refine (tally_product (hi.toPrepared.list_nn q) (hi.toPrepared.list_nn q') D Λ).trans
    ((add_le_add (hi.common_lists q q') (hi.independent_cost
      (hi.toPrepared.list_nn q') (hi.toPrepared.list_mass q') q)).trans ?_)
  have hp := hi.intensity.trans hi.rate
  have he : 0 ≤ p * trialRate N 1000 := by unfold trialRate; positivity
  have hn : 1 ≤ (N:ℝ)^2 := one_le_pow₀ (by linarith only [hi.size.large])
  have hg := rate_gap (m := 200) (b := 2) (d := 1000) hi.size.large (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hg hp,mul_le_mul_of_nonneg_right hn he,he]

omit [DecidableEq I] in
theorem intersection (q q' : Item Ω) :
    S.interaction D N q q' ≤ radialCost A * (N:ℝ)^2 := by
  have hu : ((D.foot q').card:ℝ) ≤ (N:ℝ)^2 := by
    rw [sq]
    exact (hi.length q').trans (mul_le_mul_of_nonneg_right hi.size.length (by positivity))
  have hp : 0 < A := by linarith only [hi.geo.growth.large]
  have hn : 1 ≤ (N:ℝ) := by linarith only [hi.size.large]
  refine (sum_le_sum fun v _ => hi.geo.growth.site_cost hn q v).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hu (by unfold radialCost; positivity)

end Interactive
end Scheme

end LinearCycles.ListChoice
end
