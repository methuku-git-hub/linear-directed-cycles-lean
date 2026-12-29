module

public import LinearCycles.CorrectionProduct

/-! Pointwise comparison for the actual recursion, with its normalization estimates discharged. -/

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


theorem Controlled.recursive_comparison (hc : S.Controlled N p c M)
    (ht : D.Pins T N) (hs : D.Principal T S.metric N p (c*S.multiplier) S.fog k s)
    (ha : D.Trial s p) (hu : S.normalizationFactor A (mixedFactor A) ≤ M)
    (hk : goal N/2 ≤ phase N p k) (hl : goal N/2 ≤ phase N p (k+1))
    (hi : S.Interactive D (S.board N p c M k Z) s.item ha.law A N p (theta N p (c*S.multiplier) k))
    (hr : D.Removed s t (served x H) f)
    (hw : ∀ q, t.item q ≤ S.updated D (independent ha.law) T N
      (S.corrections D (S.board N p c M k Z) s.item (independent ha.law)) x s.item q)
    (hp : S.paid D (S.board N p c M k Z) s.item N p H) :
    S.score D (S.board N p c M (k+1)
      (S.newSignal D (S.board N p c M k Z) s.item (independent ha.law) x)) t.item a -
      S.score D (S.board N p c M k Z) s.item a ≤
      S.statistic D (independent ha.law) s T (S.board N p c M k Z) N p
        (S.inputs D (S.board N p c M k Z) s.item (independent ha.law)) a x := by
  refine hc.compared (G := (S.inputs D (S.board N p c M k Z) s.item (independent ha.law))) ht hs ha
    hi.geo.growth (mixedFactor_nn hi.geo.growth.large) hu hk hl ?_ hr hw hp
  exact fun q _ => ⟨_,hi.moments q⟩

end Scheme

end LinearCycles.ListChoice
end
