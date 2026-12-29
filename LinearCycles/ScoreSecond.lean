module

public import LinearCycles.ScoreSecondBudget

/-! Second moment of the score increment statistic. The small family-weight bound comes from the same strong-site cap used to pay for rejections. -/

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

variable {ha : D.Trial s p}
namespace Round
variable (hr : S.Round D B T A N p θ s ha)
include hr

theorem pointwise_square (hv : S.valid a) (x : Proposals Ω) :
    S.errorAt D B s (independent ha.law) T N p a x ^ 2 ≤ 4 * (
      ((independent ha.law).center (S.lastInput D B s.item (independent ha.law) a) x)^2 +
      S.leftoverSum D B s.item (independent ha.law) T N a x ^ 2 +
      9 * S.activeMass D B s.item a x ^ 2 + 144*p^2) := by
  let P := independent ha.law
  let y := S.maskedSum D B s.item P T N a x
  let u := S.share D B s.item a
  have hh := hr.mask_range a x
  have ht := hr.share a
  have hb := round_bias hr.clock hr.size.large ht.1 ht.2 hh.1 hh.2
  have hg := hr.active_bound a x
  refine le_trans (le_of_eq ?_) (four_errors hb.1 hb.2 hg.1 hg.2)
  congr 1
  change (y+3*rejectionBudget N p u)/(1-pace N p) - u - S.signalSum D B s.item P a x = _
  have he := hr.geo.order.mask_split hv D B s.item P T N x
  dsimp only [y,u,P] at he ⊢
  linarith only [he]

theorem second_of_cap (hv : S.valid a) (hu : ∀ i, S.familyWeight D B s.item a i ≤ trialRate N 2000) :
    (independent ha.law).mean (fun x => S.errorAt D B s (independent ha.law) T N p a x ^ 2) ≤
      p * trialRate N 1900 := by
  refine ((independent ha.law).mono (hr.pointwise_square hv)).trans ?_
  rw [Law.scale,Law.plus,Law.plus,Law.plus,Law.scale,Law.mean_const]
  refine le_trans ?_ (square_budget hr.size.large ha.pos.le hr.small)
  linarith only [hr.toPrepared.residual hv,hr.leftover_second a,hr.activation_second hu]

theorem second (hv : S.valid a) (hl : S.LossScale N K B₁ d) (hb : 2100 ≤ B₁)
    (hc : S.Affordable D B s.item N) (hu : 1 ≤ B.unit*(N:ℝ)^12)
    (hs : StrongCap D s (trialRate N (d/2+K))) :
    (independent ha.law).mean (fun x => S.errorAt D B s (independent ha.law) T N p a x ^ 2) ≤
      p * trialRate N 1900 := by
  refine hr.second_of_cap hv fun i => ?_
  exact ((family_cap hc hr.board hl.charge.pos hu (hl.rate _).le hs a i).trans hl.peak).trans
    (rate_anti (by linarith only [hr.size.large]) (by have := hl.sparse; omega))

end Round
end Scheme

end LinearCycles.ListChoice
end
