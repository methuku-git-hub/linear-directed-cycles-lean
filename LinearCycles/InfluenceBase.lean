module

public import LinearCycles.InfluenceMass

/-! A single lower threshold for the base radius works for all larger horizons and all proposal laws. -/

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

structure HighBase (A : ℝ) (J : ℕ) : Prop where
  large : 16 ≤ J
  tail : 4608*(1+A) ≤ J
  total : 24*A*(1+A) ≤ J
  log : exp 8 ≤ J
  split : ∀ h > J, (1+(previous h:ℝ))^2 ≤ 1+(h:ℝ) ∧ previous h < h

theorem high_base (A : ℝ) : ∀ᶠ J in Filter.atTop, HighBase A J := by
  obtain ⟨L,hl,hc⟩ := previous_start
  filter_upwards [Filter.eventually_ge_atTop L,
    Filter.eventually_ge_atTop ⌈4608*(1+A)⌉₊,Filter.eventually_ge_atTop ⌈24*A*(1+A)⌉₊,
    Filter.eventually_ge_atTop ⌈exp 8⌉₊] with J h₁ h₂ h₃ h₄
  exact ⟨hl.trans h₁,(Nat.le_ceil _).trans (Nat.cast_le.mpr h₂),
    (Nat.le_ceil _).trans (Nat.cast_le.mpr h₃),(Nat.le_ceil _).trans (Nat.cast_le.mpr h₄),
    fun h hn => hc h (h₁.trans_lt hn)⟩

structure Geometry (S : Scheme V) (D : Lists I V Ω) (A : ℝ) : Prop where
  order : S.Ordered
  base : HighBase A S.base
  growth : S.Growth D A
  volume : S.Volume A

def VectorLimits (S : Scheme V) (j : Key V) (b : V → ℝ) :=
  (∀ v, b v ≤ psi j.2 ^ 20 * psi (S.radius j.1)) ∧
  (∑ v, b v) ≤ scaleCost j.2 * psi (S.radius j.1)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]
variable (hgeo : S.Geometry D A)

theorem VectorLimits.peak (he : S.VectorLimits ι g₁) (v : V) : g₁ v ≤ 1 :=
  (he.1 v).trans ((mul_le_of_le_one_right (pow_nonneg psi_range.1.le _) psi_range.2).trans
    (pow_le_one₀ psi_range.1.le psi_range.2))

theorem VectorLimits.mass (he : S.VectorLimits ι g₁) (ht : ι.2 ≤ l) :
    ∑ v, g₁ v ≤ scaleCost l :=
  he.2.trans ((mul_le_of_le_one_right (scale_pos _).le psi_range.2).trans (scale_mono ht))

include hgeo

theorem Geometry.central : 24*A ≤ S.base := by
  linarith only [hgeo.base.tail,hgeo.growth.large]

theorem Geometry.top : 4608*(1+A) ≤ S.height :=
  hgeo.base.tail.trans (Nat.cast_le.mpr (S.above _ hgeo.order.top).le)

include hi in
theorem Geometry.max_budget :
    24 * maxCost A (previous ι.2) ≤ psi ι.2 ^ 20 * psi (S.radius ι.1) := by
  obtain ⟨hh,hl⟩ := mem_filter.mp hi.2
  have hp : 24*(1+A) ≤ ι.2 := by
    linarith only [hgeo.base.tail,hgeo.growth.large,Nat.cast_le (α := ℝ) |>.mpr (S.above _ hh).le]
  refine (max_small hgeo.growth.large hp (hgeo.order.lower _ hh) (previous_decay _)).trans ?_
  rw [show 21 = 20+1 by rfl,pow_succ]
  exact mul_le_mul_of_nonneg_left (psi_anti (Nat.cast_nonneg _) (Nat.cast_le.mpr hl.le))
    (pow_nonneg psi_range.1.le _)

include hi in
theorem Geometry.sum_budget :
    24 * sumCost A (A*ι.2) (previous ι.2) ≤ scaleCost ι.2 * psi (S.radius ι.1) := by
  obtain ⟨hh,hl⟩ := mem_filter.mp hi.2
  have hn : (S.base:ℝ) ≤ ι.2 := Nat.cast_le.mpr (S.above _ hh).le
  refine (sum_small hgeo.growth.large (hgeo.base.total.trans hn) (hgeo.base.log.trans hn)
    (hgeo.order.lower _ hh) (previous_cost (hgeo.base.split _ (S.above _ hh)).1)).trans ?_
  exact mul_le_mul_of_nonneg_left (psi_anti (Nat.cast_nonneg _) (Nat.cast_le.mpr hl.le))
    (scale_pos _).le

end Scheme

end LinearCycles.ListChoice
end
