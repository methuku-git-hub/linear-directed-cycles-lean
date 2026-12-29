module

public import LinearCycles.SingleOffer

/-! The square of the weighted change at an ordinary insertion has expectation at most the site intensity times the fifteenth power of the decay. -/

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
variable (ho : S.Ordered) (hB : B.Admissible) (hw : ∀ q, 0 ≤ W q) (hl : l ≤ S.height)
    (hf : S.Fading D B W a) (hs : ∀ q, S.Separated D a l q (Q q))
    (hg : S.Growth D A)
variable [Fintype V] (hv : S.Volume A)
    (hi : S.keyed ι)
variable (hfade : ∀ a, S.valid a → S.Fading D B W a)
variable (hgeo : S.Geometry D A)
    (hind : ∀ j, S.keyed j → S.rank j < S.rank ι → S.VectorLimits j (S.vectors D B W j))

theorem square_absorb {b : ℝ} (hb : 0 < b) (he : b ≤ 1/2) (ht : 0 ≤ θ)
    (hh : 8*θ ≤ b^19) :
    b^19 * θ * (b^2)⁻¹ + 4*θ^2*((b^2)⁻¹)^2 ≤ θ*b^15 := by
  have hp : 2*b^2 ≤ 1 := by nlinarith only [hb,he]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ θ*b^19),
    mul_le_mul_of_nonneg_right hh ht]

theorem Geometry.second (hgeo : S.Geometry D A) (hB : B.Admissible)
    (hw : ∀ q, 0 ≤ W q) (hfade : ∀ a, S.valid a → S.Fading D B W a) (hi : S.keyed ι)
    (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ) (ht : 0 ≤ θ)
    (hh : 8*θ ≤ psi S.height ^ 19) :
    (independent Λ).mean (fun x => (S.inputs D B W (independent Λ) ι x)^2) ≤
      θ * psi ι.2 ^ 15 := by
  have hp := (psi_range (u := ι.2)).1
  have he := (mem_filter.mp hi.2).1
  have hu : 2 ≤ (ι.2:ℝ) := by exact_mod_cast level_pos he
  have hv : psi ι.2 ≤ 1/2 := by linarith only [psi_small hu,mul_le_mul_of_nonneg_right hu hp.le]
  have hx := pow_le_pow_left₀ psi_range.1.le
    (psi_anti (Nat.cast_nonneg _) (Nat.cast_le.mpr (S.below _ he))) 19
  exact (input_moment hgeo.order hB hw hi hl (by positivity : 0 ≤ psi ι.2 ^ 19) ht
    (hgeo.offer hB hw hfade hi) ((hgeo.limits hB hw hi hfade).mass le_rfl)).trans
      (square_absorb hp hv ht (hh.trans hx))

theorem Geometry.tail_second (hgeo : S.Geometry D A) (hB : B.Admissible)
    (hw : ∀ q, 0 ≤ W q) (hfade : ∀ a, S.valid a → S.Fading D B W a) (ha : S.valid a)
    (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ) (ht : 0 ≤ θ)
    (hu : 0 ≤ u) (hn : ∀ q, ((D.foot q).card:ℝ) ≤ u)
    (hm : 12 * sumCost A u S.height ≤ (N:ℝ)^2) :
    (independent Λ).mean (fun x => (S.lastInput D B W (independent Λ) a x)^2) ≤
      u * exp (-(2*(S.height:ℝ))) * θ * (N:ℝ)^2 + 4*θ^2*(N:ℝ)^4 := by
  refine (tail_moment hgeo.order hB hw a hl (mul_nonneg hu (exp_pos _).le) ht
    (hgeo.tail_offer hB hw hfade ha hu hn) ((hgeo.tail_sum hB hw hfade hu hn a).trans hm)).trans_eq ?_
  ring

end Scheme

end LinearCycles.ListChoice
end
