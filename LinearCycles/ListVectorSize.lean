module

public import LinearCycles.TailLimits

/-! Sum all influence terms on a list before any omissions. This accounts for the contact sites and every key at every index. -/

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

omit [DecidableEq I]

omit [Fintype I] [∀ i, Fintype (Ω i)] [Fintype V] in
theorem level_count (S : Scheme V) : S.levels.card ≤ S.height := by
  have hs : S.levels ⊆ Icc 1 S.height := by
    intro h hh
    exact mem_Icc.mpr ⟨one_le_two.trans (level_pos hh),S.below _ hh⟩
  simpa [Nat.card_Icc] using card_le_card hs

omit [Fintype I] [∀ i, Fintype (Ω i)] [Fintype V] in
theorem full_sum (S : Scheme V) (D : Lists I V Ω) (q : Item Ω) (f : Key V → ℝ) :
    (∑ j ∈ (S.full D q).keys, f j) =
      ∑ h ∈ S.levels, ∑ a ∈ S.atLevel D q h, f ⟨a,h⟩ := by
  unfold full
  dsimp only
  rw [Finset.sum_sigma]
  simp only [atLevel,sum_filter]
  rw [sum_comm (s := S.levels)]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show S.steps a ⊆ S.levels from filter_subset _ _)]

omit [Fintype I] [∀ i, Fintype (Ω i)] [Fintype V] in
theorem level_full (ha : a ∈ S.atLevel D q h) :
    (⟨a,h⟩ : Key V) ∈ (S.full D q).keys := by
  obtain ⟨ha,hh⟩ := mem_filter.mp ha
  exact key_full.mpr ⟨mem_tests.mp ha,hh⟩

include hB hw hgeo hfade

theorem Geometry.list_layer (hh : h ∈ S.levels) (hu : ((D.foot q).card:ℝ) ≤ u) :
    (∑ a ∈ S.atLevel D q h, ∑ v, S.vectors D B W ⟨a,h⟩ v) ≤
      u * (A*S.height) * scaleCost S.height := by
  have ht := S.below _ hh
  have hp : 0 < A := by linarith only [hgeo.growth.large]
  have he : ((S.atLevel D q h).card:ℝ) ≤ (D.foot q).card * (A*h) :=
    hgeo.growth.roots hh (Subset.refl _) (fun a ha => (mem_tests.mp (mem_filter.mp ha).1).2.2.1)
  refine le_trans (b := ∑ _a ∈ S.atLevel D q h, scaleCost S.height)
    (sum_le_sum fun a ha => (hgeo.limits hB hw (full_keyed (level_full ha)) hfade).mass ht) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (he.trans (mul_le_mul hu (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hp.le)
      (by positivity) ((Nat.cast_nonneg _).trans hu))) (scale_pos _).le

theorem Geometry.list_mass (hu : ((D.foot q).card:ℝ) ≤ u) :
    ∑ v, S.listVector D B W q v ≤ sumCost A u S.height := by
  have he := sum_le_sum (s := S.levels) (fun h hh => hgeo.list_layer hB hw hfade hh hu)
  rw [← full_sum (f := fun j => ∑ v, S.vectors D B W j v),sum_const,nsmul_eq_mul] at he
  have hp : 0 < A := by linarith only [hgeo.growth.large]
  have hh := scale_pos S.height
  have hn := (Nat.cast_nonneg _).trans hu
  have ht := he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr S.level_count)
    (by positivity))
  unfold listVector Retained.vector
  rw [sum_add_distrib,sum_comm,sum_comm (t := (S.full D q).keys)]
  have hs : (∑ z ∈ (S.full D q).sites, ∑ v, Lists.point z v) = ((D.foot q).card:ℝ) := by
    simp [full,Lists.point]
  rw [hs]
  exact (add_le_add hu ht).trans_eq (by unfold sumCost; ring)

end Scheme

end LinearCycles.ListChoice
end
