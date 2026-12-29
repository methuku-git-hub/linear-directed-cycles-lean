module

public import LinearCycles.VectorListProduct

/-! A uniform radial sum from linear growth. Shift the integer shell by two so that the inverse-square bound includes the central shell. -/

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

def ringIndex (t : ℝ) := ⌊t⌋₊ + 2

theorem ringIndex_bounds {t : ℝ} (ht : 0 ≤ t) :
    2 ≤ ringIndex t ∧ t ≤ ringIndex t ∧ (ringIndex t:ℝ) ≤ 2*(1+t) := by
  unfold ringIndex
  push_cast
  exact ⟨trivial,by linarith only [Nat.lt_floor_add_one t],by linarith only [Nat.floor_le ht,ht]⟩

theorem ring_decay {t : ℝ} (ht : 0 ≤ t) :
    psi t ≤ 8 * exp 9 / (ringIndex t:ℝ)^3 := by
  have he := ringIndex_bounds ht
  have hp : 0 < (ringIndex t:ℝ) := by exact_mod_cast (show 0 < ringIndex t from by omega)
  refine (Pieces.psi_inverse ht).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_pow_left₀ hp.le he.2.2 3
  have hu := pow_le_pow_right₀ (show 1 ≤ 1+t by linarith) (by norm_num : 3 ≤ 6)
  linarith only [mul_le_mul_of_nonneg_left hh (exp_pos 9).le,
    mul_le_mul_of_nonneg_left hu (exp_pos 9).le]

def radialCost (A : ℝ) := 8 * exp 9 * A + 1

omit [Fintype I] [∀ i, Fintype (Ω i)] [DecidableEq I]

theorem Growth.site_sum (hg : S.Growth D A) (q : Item Ω) (y : V) :
    S.siteSum D q y ≤ 8 * exp 9 * A := by
  let len := fun x => ringIndex (S.metric.dist x y)
  let E := (D.foot q).image len
  have ha : 0 < A := by linarith only [hg.large]
  have hs (n) (hn : n ∈ E) : 2 ≤ n := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hn
    exact (ringIndex_bounds (S.metric.nn x y)).1
  have hu : ∑ n ∈ E, 1/(n:ℝ)^2 ≤ 1 := by
    rw [← sum_attach E (fun n => 1/(n:ℝ)^2)]
    simpa using Kernel.length_loss (len := fun j : ↥E => j.val)
      (w := fun j : ↥E => 1/(j.val:ℝ)^2) Subtype.val_injective (m := 1) le_rfl
      (fun j => hs _ j.property) (fun _ => le_rfl)
  unfold siteSum
  rw [← sum_fiberwise_of_maps_to (g := len) (t := E) (fun _ hx => mem_image_of_mem _ hx)]
  refine le_trans (b := (8 * exp 9 * A) * ∑ n ∈ E, 1/(n:ℝ)^2) ?_
    (mul_le_of_le_one_right (by positivity) hu)
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hh : 2 ≤ (n:ℝ) := by exact_mod_cast hs n hn
  have hp : 0 < (n:ℝ) := by linarith
  let F := (D.foot q).filter (fun x => len x = n)
  have hf : F ⊆ S.inside D q y n := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he]
    exact mem_filter.mpr ⟨hx,by rw [S.metric.symm]; exact (ringIndex_bounds (S.metric.nn x y)).2.1⟩
  have hq := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hf)).trans
    (hg.bound _ _ _ (by linarith only [hh]))
  refine le_trans (b := ∑ _x ∈ F, 8*exp 9 / (n:ℝ)^3)
    (sum_le_sum fun x hx => ?_) ?_
  · rw [← (mem_filter.mp hx).2]
    exact ring_decay (S.metric.nn _ _)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq (by field_simp)

theorem Growth.site_cost (hg : S.Growth D A) (hn : 1 ≤ (N:ℝ)) (q : Item Ω) (y : V) :
    S.siteCost D N q y ≤ radialCost A := by
  refine add_le_add (hg.site_sum _ _) ?_
  split
  · exact rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  exact zero_le_one

end Scheme

end LinearCycles.ListChoice
end
