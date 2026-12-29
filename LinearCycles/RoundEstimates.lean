module

public import LinearCycles.ScoreSecond

/-! Construct the proposal and moment estimates for a full controlled round from the geometric and weight bounds before sampling. -/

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


theorem Controlled.statistic_estimates (hg : S.Controlled N (trialRate N B₁) c M)
    (hk : goal N/2 ≤ phase N (trialRate N B₁) k)
    (hc : S.Affordable D (S.board N (trialRate N B₁) c M k Z) s.item N) (hf : S.FarBound D s)
    (ht : D.Pins T N) (hs : D.Principal T S.metric N (trialRate N B₁) (c*S.multiplier) S.fog k s)
    (ha : D.Trial s (trialRate N B₁)) (hgeo : S.Geometry D A) (hi : S.height = topIndex N)
    (hn : EndArea A N) (hl : ∀ q, ((D.foot q).card:ℝ) ≤ A*N)
    (hd : S.FewEnds D N) (hm : S.LossScale N K B₁ d) (hb : 2100 ≤ B₁)
    (hw : StrongCap D s (trialRate N (d/2+K))) (hv : S.valid a) :
    let P := independent ha.law
    let B := S.board N (trialRate N B₁) c M k Z
    let X := S.errorAt D B s P T N (trialRate N B₁) a
    P.mean X ≤ trialRate N B₁ * trialRate N 210 ∧
      P.mean (fun x => (X x)^2) ≤ trialRate N B₁ * trialRate N 1900 := by
  have hp := rate_anti (N := N) (by linarith only [hn.charge.four]) hb
  have hr := hg.round hk hc hf ht hs ha hgeo hi hn hl hp hd
  exact ⟨hr.first a,hr.second hv hm hb hc (hg.floor hk Z) hw⟩

end Scheme

end LinearCycles.ListChoice
end
