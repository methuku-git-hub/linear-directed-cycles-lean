module

public import LinearCycles.VectorSources

/-! At a fixed root the sum of fourth powers of decay is bounded independently of the height. -/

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
variable {g₂ : V → ℝ} {x₀ y₀ : V}
    {σ : V ⊕ Key V} {ω : ℕ → ℝ}

omit [DecidableEq I]
section
omit [Fintype I] [∀ i, Fintype (Ω i)]

theorem level_weight (hh : h ∈ S.levels) (ha : 0 ≤ A) :
    psi h ^ 4 * (A*h) ≤ A * ((h:ℝ)^2)⁻¹ := by
  have hu : 2 ≤ (h:ℝ) := by exact_mod_cast level_pos hh
  have hx : 0 < (h:ℝ) := by linarith
  have hp := (psi_range (u := h)).1
  have hm : ((h:ℝ) * psi h)^3 * psi h ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) psi_range.2).trans
      (pow_le_one₀ (by positivity) (psi_small hu))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm ha]

theorem Growth.decay_sum (hg : S.Growth D A) (hw : ∀ v, 0 ≤ g₁ v) (q : Item Ω) :
    (∑ σ ∈ S.sources D q, psi (depth σ) ^ 4 * g₁ (origin σ)) ≤
      (1+A) * ∑ v ∈ D.foot q, g₁ v := by
  have ha : 0 ≤ A := by linarith only [hg.large]
  refine (hg.group_sources (ω := fun h => psi h ^ 4) hw
    (fun _ => pow_nonneg psi_range.1.le _) q).trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun _ _ => hw _))
  refine add_le_add (pow_le_one₀ psi_range.1.le psi_range.2)
    ((sum_le_sum fun h hh => level_weight hh ha).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right ha S.level_sum

theorem Growth.source_count (hg : S.Growth D A) (q : Item Ω) :
    ((S.sources D q).card:ℝ) ≤ (1 + A*(S.height:ℝ)^2) * (D.foot q).card := by
  have hp : 0 < A := by linarith only [hg.large]
  have hm := hg.group_sources (g₁ := fun _ => 1) (ω := fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one) q
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity))
  refine (sum_le_sum (s := S.levels) (fun h hh =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (S.below _ hh)) hp.le)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr S.level_count) (by positivity)).trans_eq (by ring)

end
variable [Fintype V]
namespace Prepared
variable (hrd : S.Prepared D B W Λ A N p θ)
include hrd

theorem source_count (q : Item Ω) : ((S.sources D q).card:ℝ) ≤ (N:ℝ)^2 := by
  have ha : 0 < A := by linarith only [hrd.geo.growth.large]
  have hh := cost_at_least_one S.height
  have he := hrd.mass
  unfold sumCost at he
  refine (hrd.geo.growth.source_count q).trans
    ((mul_le_mul_of_nonneg_left (hrd.length q) (by positivity)).trans ?_)
  linarith only [he, mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ A*(S.height:ℝ)^2*(A*N)),show 0 ≤ A*N by positivity,
    show 0 ≤ A*(S.height:ℝ)^2*(A*N) by positivity]

theorem source_sum {e : ℝ} {f : (V → ℝ) → ℝ} (hw : ∀ v, 0 ≤ g₁ v) (he : 0 ≤ e)
    (hf : ∀ b y h, S.LocalVector D b y h → f b ≤ psi h ^ 4 * g₁ y + e) (q : Item Ω) :
    (∑ σ ∈ S.sources D q, f (S.coeff D B W σ)) ≤
      (1+A) * (∑ v ∈ D.foot q, g₁ v) + (N:ℝ)^2 * e := by
  refine (sum_le_sum fun σ hs => hf _ _ _ (hrd.source hs)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (hrd.geo.growth.decay_sum hw q) (mul_le_mul_of_nonneg_right (hrd.source_count q) he)

end Prepared

end Scheme

end LinearCycles.ListChoice
end
