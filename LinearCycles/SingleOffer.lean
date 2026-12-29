module

public import LinearCycles.ListVectorSize

/-! Only the sites of the proposal inside the support ball contribute. The linear growth bound absorbs their number into one power of the decay. -/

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

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] [Fintype V] in
theorem offer_cost (ha : 2 ≤ A) (ht : exp 8 ≤ (h:ℝ)) (hh : 4*A ≤ (h:ℝ)) :
    A * (4*(h:ℝ)) * psi h ^ 20 ≤ psi h ^ 19 := by
  have hn : 1 ≤ (h:ℝ) := by linarith
  have hp := (psi_range (u := h)).1
  have hu : A * (4*(h:ℝ)) ≤ (h:ℝ)^8 := by
    refine le_trans ?_ (pow_le_pow_right₀ hn (by norm_num : 2 ≤ 8))
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) h)]
  have he := (mul_le_mul_of_nonneg_right hu hp.le).trans (psi_eighth ht)
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hp.le 19)]

omit [DecidableEq I] in
theorem Geometry.offer (hgeo : S.Geometry D A) (hB : B.Admissible)
    (hw : ∀ q, 0 ≤ W q) (hfade : ∀ a, S.valid a → S.Fading D B W a) (hi : S.keyed ι)
    (i : I) (o : Option (Ω i)) :
    D.offerValue (S.vectors D B W ι) i o ≤ psi ι.2 ^ 19 := by
  have hp := (psi_range (u := ι.2)).1
  cases o with
  | none =>
    rw [offerValue,no_offer,sum_empty]
    positivity
  | some u =>
    let E := S.inside D ⟨i,u⟩ ι.1.1 (4*ι.2)
    have he : D.offerValue (S.vectors D B W ι) i (some u) =
        ∑ v ∈ E, S.vectors D B W ι v := by
      refine (sum_subset (show E ⊆ D.sites i u from filter_subset _ _) ?_).symm
      intro v hv hn
      exact hgeo.order.vector_support hi D B W (fun hz => hn (mem_filter.mpr ⟨hv,hz⟩))
    rw [he]
    have hl := (mem_filter.mp hi.2).1
    have hh : (S.base:ℝ) ≤ ι.2 := Nat.cast_le.mpr (S.above _ hl).le
    have ht : 4*A ≤ ι.2 := by linarith only [hgeo.central,hgeo.growth.large,hh]
    have hf : (E.card:ℝ) ≤ A*(4*ι.2) := hgeo.growth.bound _ _ _
      (by linarith only [level_one hl])
    have hm := (hgeo.limits hB hw hi hfade).1
    refine le_trans (b := ∑ _v ∈ E, psi ι.2 ^ 20) (sum_le_sum fun v _ =>
      (hm v).trans (mul_le_of_le_one_right (by positivity) psi_range.2)) ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans
      (offer_cost hgeo.growth.large (hgeo.base.log.trans hh) ht)

end Scheme

end LinearCycles.ListChoice
end
