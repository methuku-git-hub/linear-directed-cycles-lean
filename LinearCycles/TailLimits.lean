module

public import LinearCycles.OrdinaryLimits

/-! Beyond the horizon no same-root terms remain. Bound the maximum directly and keep the factor for the list length explicit in the sum. -/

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

include hgeo hB hw hfade
omit [DecidableEq I]

theorem Geometry.tail_max (ha : S.valid a) (v : V) :
    S.tailVector D B W a v ≤ exp (-(2*(S.height:ℝ))) := by
  refine (combine_max hgeo.order hB hw le_rfl (hfade a ha) (S.last_separated D a)
    hgeo.growth hgeo.volume v (le_refl (0:ℝ)) ?_ ?_ ?_).trans ?_
  · intro q
    rw [distant_central,sum_empty]
  · intro q j hj
    have he := full_keyed (distant_full (mem_filter.mp hj).1)
    exact (hgeo.limits hB hw he hfade).peak v
  · intro q j hj
    have he := full_keyed (distant_full (mem_filter.mp hj).1)
    exact hgeo.order.vector_support he D B W
  rw [add_zero]
  exact tail_small hgeo.growth.large hgeo.top

theorem Geometry.tail_sum (hu : 0 ≤ u) (hn : ∀ q, ((D.foot q).card:ℝ) ≤ u) (a : V × V) :
    ∑ v, S.tailVector D B W a v ≤ 12 * sumCost A u S.height := by
  have hp : 0 < A := by linarith only [hgeo.growth.large]
  have hh : 0 ≤ sumCost A u S.height := by
    have := scale_pos S.height
    unfold sumCost
    positivity
  refine (combine_mass hB hw (le_refl (0:ℝ)) hh ?_ ?_).trans_eq (by rw [add_zero])
  · intro q
    rw [distant_central,sum_empty]
  intro q
  have hs := S.last_separated D a q
  refine hs.outer_mass hgeo.growth (S.last_enclosed D a q) (scale_pos _).le (hn q) ?_
  intro j hj
  have he := hs.keys j hj
  exact (hgeo.limits hB hw (full_keyed he.1) hfade).mass he.2.1

theorem Geometry.tail_offer (ha : S.valid a) (hu : 0 ≤ u) (hn : ∀ q, ((D.foot q).card:ℝ) ≤ u)
    (i : I) (o : Option (Ω i)) :
    D.offerValue (S.tailVector D B W a) i o ≤ u * exp (-(2*(S.height:ℝ))) := by
  refine le_trans (b := ∑ _v ∈ D.offered i o, exp (-(2*(S.height:ℝ))))
    (sum_le_sum fun v _ => hgeo.tail_max hB hw hfade ha v) ?_
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  cases o with
  | none =>
    rw [no_offer,card_empty,Nat.cast_zero]
    exact hu
  | some z => exact hn ⟨i,z⟩

end Scheme

end LinearCycles.ListChoice
end
