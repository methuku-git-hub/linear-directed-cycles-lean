module

public import LinearCycles.LocalVector
public import LinearCycles.RootPairDecay

/-! The strong-visit contribution of any two vectors, including unit masses, decays in the distance between their roots. -/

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

namespace LocalVector
variable (hb : S.LocalVector D g₁ x₀ h) (hc : S.LocalVector D g₂ y₀ l)
include hb hc

theorem larger (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ) (ht : 0 ≤ θ) (hh : l ≤ h) :
    D.commonImpact Λ g₁ g₂ ≤ θ * psi h ^ 17 := by
  have hp := (psi_range (u := h)).1
  refine (common_le hb.offer hc.nn Λ).trans ((mul_le_mul_of_nonneg_left
    ((impact_bound hc.nn hl).trans (mul_le_mul_of_nonneg_left
      (hc.mass.trans (scale_mono hh)) ht)) (by positivity)).trans_eq ?_)
  unfold scaleCost
  field_simp

theorem cap (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ) (ht : 0 ≤ θ) :
    pairCost (D.jointLoad Λ) g₁ g₂ ≤ θ * psi (max h l : ℕ) ^ 17 := by
  refine (pairCost_joint hb.nn hc.nn D Λ).trans ?_
  rcases le_total h l with he|he
  · rw [D.common_symm,max_eq_right he]
    exact hc.larger hb hl ht he
  rw [max_eq_left he]
  exact hb.larger hc hl ht he

omit [DecidableEq I] in
theorem separated {e : ℝ} (he : 0 ≤ e) (ht : 0 ≤ θ)
    (hj : ∀ v z, D.jointLoad Λ v z ≤ θ * exp (-S.metric.dist v z) + e)
    (hf : 16*((max h l:ℕ):ℝ) < S.metric.dist x₀ y₀) :
    pairCost (D.jointLoad Λ) g₁ g₂ ≤
      scaleCost (max h l) ^ 2 * (θ * exp (-S.metric.dist x₀ y₀/2) + e) := by
  have hx (v z) (hv : g₁ v ≠ 0) (hz : g₂ z ≠ 0) :
      D.jointLoad Λ v z ≤ θ * exp (-S.metric.dist x₀ y₀/2) + e := by
    refine (hj v z).trans (add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) ht) le_rfl)
    linarith only [hb.far hc hf hv hz]
  refine (pairCost_limit hb.nn hc.nn hx).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [sq]
  exact mul_le_mul (hb.mass.trans (scale_mono (le_max_left _ _)))
    (hc.mass.trans (scale_mono (le_max_right _ _))) (sum_nonneg fun _ _ => hc.nn _) (scale_pos _).le

theorem joint {e : ℝ} (he : 0 ≤ e) (ht : 0 ≤ θ)
    (hl : ∀ v, Rejection.labelLoad Λ D.offered v ≤ θ)
    (hj : ∀ v z, D.jointLoad Λ v z ≤ θ * exp (-S.metric.dist v z) + e) :
    pairCost (D.jointLoad Λ) g₁ g₂ ≤
      decayCost * θ * psi h ^ 4 * psi l ^ 4 * psi (S.metric.dist x₀ y₀) +
        scaleCost S.height ^ 2 * e := by
  refine two_root_decay ht (S.metric.nn _ _) he (max_le hb.upper hc.upper) ?_
    (hb.cap hc hl ht) (hb.separated hc he ht hj)
  rcases le_total h l with h₁|h₁
  · rw [max_eq_right h₁]
    exact hc.lower
  rw [max_eq_left h₁]
  exact hb.lower

end LocalVector

end Scheme

end LinearCycles.ListChoice
end
