module

public import LinearCycles.SmoothRound

/-! Product and second moment of actual multipliers. Each factor may independently use a comparison or the full rule. -/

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


def productFactor (A : ℝ) := 81 * pairFactor A

def squareFactor (A : ℝ) := productFactor A * radialCost A + 81

theorem productFactor_nn (ha : 2 ≤ A) : 0 ≤ productFactor A :=
  mul_nonneg (by norm_num) (pairFactor_nn ha)

theorem squareFactor_nn (ha : 2 ≤ A) : 0 ≤ squareFactor A := by
  have := productFactor_nn ha
  have hp : 0 < A := by linarith
  unfold squareFactor radialCost
  positivity

namespace Smooth
variable (hi : S.Smooth D B W Λ T A N p θ)
include hi

theorem product (hr : S.Subrule D q R) (hu : S.Subrule D q' U) :
    (independent Λ).mean (fun x =>
      S.factorAt D B W (independent Λ) T N q R x *
      S.factorAt D B W (independent Λ) T N q' U x) ≤
      1 + productFactor A * θ * S.interaction D N q q' + p * trialRate N 100 := by
  refine (mean_cross _ (hi.deviation hr) (hi.deviation hu)
    (hi.expectation hr).2 (hi.expectation hu).2 (hi.toInteractive.tally_lists q q')).trans ?_
  unfold productFactor
  linarith only [factor_cross_error hi.size.large (hi.intensity.trans hi.rate)]

theorem second (hr : S.Subrule D q R) :
    (independent Λ).mean (fun x => (S.factorAt D B W (independent Λ) T N q R x - 1)^2) ≤
      squareFactor A * p * (N:ℝ)^2 := by
  let t := D.tally (independent Λ) (S.listVector D B W q)
  have he := (independent Λ).mono fun x => pow_le_pow_left₀ (abs_nonneg _) (hi.deviation hr x) 2
  simp only [sq_abs,mul_pow,Law.scale] at he
  have hh : (independent Λ).mean (fun x => t x ^ 2) ≤
      pairFactor A * θ * S.interaction D N q q + p * trialRate N 200 := by
    simp only [sq]
    exact hi.toInteractive.tally_lists q q
  have hp := hi.intensity.trans hi.rate
  have ht := hi.toInteractive.intersection q q
  have hb := pairFactor_nn hi.geo.growth.large
  have hv : θ * S.interaction D N q q ≤ p * (radialCost A * (N:ℝ)^2) :=
    mul_le_mul hi.rate ht (S.interaction_nn _ _ _ _) hp
  have hn : 1 ≤ (N:ℝ) := by linarith only [hi.size.large]
  have hw : trialRate N 200 ≤ (N:ℝ)^2 := by
    refine (rate_anti hn (by norm_num : 0 ≤ 200)).trans ?_
    simpa only [trialRate,pow_zero,div_one] using (one_le_pow₀ hn (n := 2))
  refine he.trans ?_
  change (9:ℝ)^2 * (independent Λ).mean (fun x => t x ^ 2) ≤ _
  unfold squareFactor productFactor
  linarith only [hh,mul_le_mul_of_nonneg_left hv hb,mul_le_mul_of_nonneg_left hw hp]

end Smooth
end Scheme

end LinearCycles.ListChoice
end
