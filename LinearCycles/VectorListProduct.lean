module

public import LinearCycles.InteractionErrors

/-! The contribution of one vector against a list, with distance decay and an additional charge only on the fixed neighborhood. -/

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


def interactionFactor (A : ℝ) := (1+A)*decayCost

theorem interaction_large (ha : 2 ≤ A) : 1 ≤ interactionFactor A :=
  one_le_mul_of_one_le_of_one_le (by linarith) decay_large

namespace Interactive
variable (hi : S.Interactive D B W Λ A N p θ)
include hi

theorem strong_bound (hb : S.LocalVector D g₁ y₀ h) (q : Item Ω) :
    pairCost (D.jointLoad Λ) (S.listVector D B W q) g₁ ≤
      interactionFactor A * θ * psi h ^ 4 * S.siteSum D q y₀ + p * trialRate N 1000 := by
  let w := fun z => decayCost * θ * psi h ^ 4 * psi (S.metric.dist z y₀)
  let e := scaleCost S.height ^ 2 * (6*p*S.fog)
  have hd := zero_le_one.trans decay_large
  have ht := hi.intensity
  have hp := ht.trans hi.rate
  have hψ := (psi_range (u := h)).1
  have hf : 0 ≤ 6*p*S.fog := by unfold fog; positivity
  have hw (v) : 0 ≤ w v := mul_nonneg (by positivity) psi_range.1.le
  have hn : 0 ≤ e := mul_nonneg (sq_nonneg _) hf
  rw [list_sources,pairCost_sum]
  refine (hi.toPrepared.source_sum (f := fun g => pairCost (D.jointLoad Λ) g g₁) hw hn
    (fun b y l hk => (hk.joint hb hf ht hi.load hi.pairs).trans_eq ?_) q).trans
      (add_le_add (le_of_eq ?_) hi.fog_cost)
  · unfold w e
    ring
  unfold w siteSum interactionFactor
  rw [← Finset.mul_sum]
  ring

theorem common_vector (hb : S.LocalVector D g₁ y₀ h) (q : Item Ω) :
    D.commonImpact Λ (S.listVector D B W q) g₁ ≤
      interactionFactor A * θ * psi h ^ 4 * S.siteCost D N q y₀ + p * trialRate N 1000 := by
  refine (common_split (hi.toPrepared.list_nn q) hb.nn D Λ).trans
    ((add_le_add (hi.strong_bound hb q) (hi.weak_bound hb q)).trans ?_)
  have ht := hi.intensity
  have hx : 0 ≤ (if S.accessible D q y₀ then light N else 0) := by
    unfold light
    split <;> positivity
  have hc := interaction_large hi.geo.growth.large
  unfold siteCost
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg
    (mul_nonneg ht (pow_nonneg (psi_range (u := h)).1.le 4)) hx)]

theorem tally_vector (hb : S.LocalVector D g₁ y₀ h) (q : Item Ω) :
    (independent Λ).mean (fun x => D.tally (independent Λ) (S.listVector D B W q) x *
      D.tally (independent Λ) g₁ x) ≤
      interactionFactor A * θ * psi h ^ 4 * S.siteCost D N q y₀ + θ * psi h ^ 4 := by
  have hn : ∑ v, g₁ v ≤ (N:ℝ)^2 := by
    refine (hb.mass.trans (scale_mono (hb.upper.trans_eq hi.high))).trans (hi.mixed.cost.trans ?_)
    nlinarith only [hi.size.large]
  refine (tally_product (hi.toPrepared.list_nn q) hb.nn D Λ).trans
    ((add_le_add (hi.common_vector hb q) (hi.independent_cost hb.nn hn q)).trans ?_)
  linarith only [hi.insertion_error hb.upper]

end Interactive
end Scheme

end LinearCycles.ListChoice
end
