module

public import LinearCycles.InfluenceBase

/-! Prove the simultaneous maximum and mass limits on the actual recursively defined vectors, by strong induction on the insertion rank. -/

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

include hgeo hB hw hi
omit [DecidableEq I]

include hfade hind in
theorem ordinary_max (v : V) :
    S.vectors D B W ι v ≤ psi ι.2 ^ 20 * psi (S.radius ι.1) := by
  have hh := (mem_filter.mp hi.2).1
  have hl := (hgeo.order.lower _ hh).le.trans (S.below _ hh)
  have hc : 0 ≤ psi ι.2 ^ 20 := pow_nonneg psi_range.1.le _
  have hs := hgeo.order.separated hi D
  have he (q) (j) (hj : j ∈ outward (S.interval D ι q) ι.1) :=
    interval_earlier hgeo.order (mem_filter.mp hj).1
  rw [hgeo.order.vector_eq hi]
  refine (combine_max hgeo.order hB hw hl (hfade _ hi.1) hs hgeo.growth hgeo.volume v
    (by exact div_nonneg (mul_nonneg hc (psi_range (u := S.radius ι.1)).1.le) (by norm_num) :
      0 ≤ psi ι.2 ^ 20 * psi (S.radius ι.1) / 24) ?_ ?_ ?_).trans ?_
  · intro q
    refine hgeo.order.central_charge hi hgeo.growth hgeo.central hc ?_ q
    intro j hj hr ht
    simpa only [ht] using (hind j hj hr).1 v
  · exact fun q j hj => (hind j (full_keyed (he q j hj).1) (he q j hj).2).peak v
  · exact fun q j hj => hgeo.order.vector_support (full_keyed (he q j hj).1) D B W
  have hm := hgeo.max_budget hi
  unfold maxCost at hm
  linarith only [hm]

include hind in
theorem ordinary_sum :
    ∑ v, S.vectors D B W ι v ≤ scaleCost ι.2 * psi (S.radius ι.1) := by
  have hh := (mem_filter.mp hi.2).1
  have hp : 0 < A := by linarith only [hgeo.growth.large]
  have hs := hgeo.order.separated hi D
  have hc : 0 ≤ scaleCost ι.2 * psi (S.radius ι.1) / 24 :=
    div_nonneg (mul_nonneg (scale_pos _).le psi_range.1.le) (by norm_num)
  have hu : 0 ≤ sumCost A (A*ι.2) (previous ι.2) := by
    have := scale_pos (previous ι.2)
    unfold sumCost
    positivity
  rw [hgeo.order.vector_eq hi]
  refine (combine_mass hB hw hc hu ?_ ?_).trans ?_
  · intro q
    refine hgeo.order.central_charge hi hgeo.growth hgeo.central (scale_pos _).le ?_ q
    intro j hj hr ht
    simpa only [ht] using (hind j hj hr).2
  · intro q
    refine (hs q).outer_mass hgeo.growth (S.interval_enclosed D ι q) (scale_pos _).le
      (hgeo.growth.bound q _ _ (level_one hh)) ?_
    intro j hj
    have he := interval_earlier hgeo.order (mem_filter.mp hj).1
    exact (hind j (full_keyed he.1) he.2).mass ((hs q).keys j hj).2.1
  linarith only [hgeo.sum_budget hi]

include hfade in
theorem Geometry.limits : S.VectorLimits ι (S.vectors D B W ι) := by
  induction hn : S.rank ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    have he : ∀ j, S.keyed j → S.rank j < S.rank ι → S.VectorLimits j (S.vectors D B W j) :=
      fun j hj hr => ih _ (hr.trans_eq hn) hj rfl
    exact ⟨ordinary_max hB hw hi hfade hgeo he,ordinary_sum hB hw hi hgeo he⟩

end Scheme

end LinearCycles.ListChoice
end
