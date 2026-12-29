module

public import LinearCycles.RadialSum

/-! Mixed correction moment, and hence normalization of the actual recursive update for every valid comparison. -/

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


def mixedFactor (A : ℝ) := interactionFactor A * radialCost A + 1

theorem mixedFactor_nn (ha : 2 ≤ A) : 0 ≤ mixedFactor A := by
  have hh := zero_le_one.trans (interaction_large ha)
  have hp : 0 < A := by linarith
  unfold mixedFactor radialCost
  positivity

namespace Interactive
variable (hi : S.Interactive D B W Λ A N p θ)
include hi

theorem correction_product (hj : S.keyed ι) (q : Item Ω) :
    (independent Λ).mean (fun x => D.tally (independent Λ) (S.listVector D B W q) x *
      |S.corrections D B W (independent Λ) x ι|) ≤ mixedFactor A * θ * psi ι.2 ^ 4 := by
  have hc := zero_le_one.trans (interaction_large hi.geo.growth.large)
  have hp := hi.intensity
  have hψ := (psi_range (u := ι.2)).1
  refine le_trans ?_ ((hi.tally_vector (hi.toPrepared.single hj) q).trans ?_)
  · exact Law.mono _ fun x => mul_le_mul_of_nonneg_left
      (correction_bound hi.geo.order hi.board hi.weight D _ hj x)
      (tally_nn (hi.toPrepared.list_nn q) _ _ x)
  have he := hi.geo.growth.site_cost (N := N) (by linarith only [hi.size.large]) q ι.1.1
  unfold mixedFactor
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ interactionFactor A * θ * psi ι.2 ^ 4)]

theorem moments (q : Item Ω) :
    S.Moments D q (independent Λ) B.signal (S.inputs D B W (independent Λ))
      (D.tally (independent Λ) (S.listVector D B W q)) (mixedFactor A) θ :=
  ⟨hi.toPrepared.dominates q,hi.toPrepared.small_mean q,
    fun _ hj => hi.correction_product (full_keyed hj) q,
    fun _ hj => hi.toPrepared.ordinary_second (full_keyed hj)⟩

theorem normalized (ha : S.valid a) (hm : S.normalizationFactor A (mixedFactor A) ≤ M)
    (q : Item Ω) :
    S.Normalized D (independent Λ) (S.corrections D B W (independent Λ)) q a (M*θ) :=
  (hi.moments q).normalized hi.geo.growth (mixedFactor_nn hi.geo.growth.large) ha hi.load hi.intensity hm

end Interactive
end Scheme

end LinearCycles.ListChoice
end
