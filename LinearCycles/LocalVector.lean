module

public import LinearCycles.SharedVisits

/-! Uniform bounds for a single key or a unit mass at a site, including the case of index zero. -/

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

structure LocalVector (S : Scheme V) (D : Lists I V Ω) (g : V → ℝ) (y : V) (h : ℕ) : Prop where
  index : h = 0 ∨ h ∈ S.levels
  nn : ∀ v, 0 ≤ g v
  support : ∀ v, g v ≠ 0 → S.metric.dist y v ≤ 4*h
  mass : ∑ v, g v ≤ scaleCost h
  offer : ∀ i a, D.offerValue g i a ≤ psi h ^ 19
  peak : ∀ v, g v ≤ psi h ^ 4

omit [DecidableEq I]

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem LocalVector.unit (S : Scheme V) (D : Lists I V Ω) (v : V) :
    S.LocalVector D (point v) v 0 := by
  refine ⟨Or.inl rfl,point_nn v,?_,?_,?_,?_⟩
  · intro z hz
    have : z = v := by by_contra he; simp [Lists.point,he] at hz
    simp [this,S.metric.self]
  · simp [Lists.point,scaleCost,psi]
  · intro i a
    simp [Lists.point,offerValue,psi]
    split <;> norm_num
  · intro z
    simp only [Nat.cast_zero,show psi 0 = 1 by simp [psi],one_pow]
    unfold Lists.point
    split <;> norm_num

theorem Prepared.single (hrd : S.Prepared D B W Λ A N p θ) (hi : S.keyed ι) :
    S.LocalVector D (S.vectors D B W ι) ι.1.1 ι.2 := by
  have he := hrd.geo.limits hrd.board hrd.weight hi hrd.fade
  refine ⟨Or.inr (mem_filter.mp hi.2).1,vectors_nn hrd.geo.order hrd.board hrd.weight D hi,
    fun _ hv => Classical.byContradiction fun hn => hv (hrd.geo.order.vector_support hi D B W hn),
    he.mass le_rfl,hrd.geo.offer hrd.board hrd.weight hrd.fade hi,?_⟩
  intro v
  exact (he.1 v).trans ((mul_le_of_le_one_right (pow_nonneg psi_range.1.le _) psi_range.2).trans
    (pow_le_pow_of_le_one psi_range.1.le psi_range.2 (by norm_num)))

namespace LocalVector
variable (hg : S.LocalVector D g₁ x₀ h)
include hg
omit [Fintype I] [∀ i, Fintype (Ω i)]

theorem upper : h ≤ S.height :=
  hg.index.elim (fun he => by rw [he]; exact Nat.zero_le _) (S.below h)

theorem lower : (h:ℝ) = 0 ∨ 16 ≤ (h:ℝ) := by
  rcases hg.index with rfl|hh
  · simp
  right
  exact_mod_cast S.large.trans (S.above _ hh).le

theorem far (hg' : S.LocalVector D g₂ y₀ l)
    (ht : 16*(max h l:ℕ) < S.metric.dist x₀ y₀)
    (hv : g₁ v ≠ 0) (hz : g₂ z ≠ 0) :
    S.metric.dist x₀ y₀ / 2 ≤ S.metric.dist v z := by
  have hh : (h:ℝ) ≤ (max h l:ℕ) := Nat.cast_le.mpr (le_max_left _ _)
  have hl : (l:ℝ) ≤ (max h l:ℕ) := Nat.cast_le.mpr (le_max_right _ _)
  have he := S.metric.triangle v z y₀
  rw [S.metric.symm z y₀] at he
  linarith only [hg.support _ hv,hg'.support _ hz,S.metric.triangle x₀ v y₀,he,hh,hl,ht]

end LocalVector

end Scheme

end LinearCycles.ListChoice
end
