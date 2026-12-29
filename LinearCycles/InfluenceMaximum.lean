module

public import LinearCycles.VectorSize

/-! Polynomial costs in the number of indices are absorbed by the exponential gap. This avoids an infinite series in the pointwise estimate. -/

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

def maxCost (A : ℝ) (l : ℕ) := (1+A*(l:ℝ)^2)*discount l

def scaleCost (h : ℕ) := (psi h ^ 2)⁻¹

def sumCost (A u : ℝ) (l : ℕ) := u*(1+A*(l:ℝ)^2*scaleCost l)

theorem scale_pos (h : ℕ) : 0 < scaleCost h :=
  inv_pos.mpr (pow_pos psi_range.1 _)

theorem scale_mono (hl : l ≤ h) : scaleCost l ≤ scaleCost h := by
  unfold scaleCost
  exact inv_anti₀ (pow_pos psi_range.1 _) (pow_le_pow_left₀ psi_range.1.le
    (psi_anti (Nat.cast_nonneg _) (Nat.cast_le.mpr hl)) 2)

theorem max_small (ha : 2 ≤ A) (hh : 24*(1+A) ≤ (h:ℝ))
    (hl : l < h) (he : exp (-(l:ℝ)) ≤ psi h ^ 20) :
    24 * maxCost A l ≤ psi h ^ 21 := by
  have hp := (psi_range (u := h)).1
  have hn : 2 ≤ (h:ℝ) := by linarith only [ha,hh]
  have ht : 24*(1+A*(l:ℝ)^2) ≤ (h:ℝ)^3 := by
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (h:ℝ))
    have hu : (l:ℝ)^2 ≤ (h:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hl.le) 2
    linarith only [hh',mul_le_mul_of_nonneg_left hu (by linarith only [ha] : 0 ≤ A),
      one_le_pow₀ (one_le_two.trans hn) (n := 2)]
  have hd : discount l ≤ psi h ^ 24 := by
    refine le_trans (b := psi h ^ 40) ?_ (pow_le_pow_of_le_one hp.le psi_range.2 (by omega))
    rw [show 40 = 20*2 by norm_num,pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le he 2)
    rw [discount,← exp_nat_mul,exp_le_exp]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) l]
  have hv' := pow_le_one₀ (mul_nonneg (Nat.cast_nonneg _) hp.le) (psi_small hn) (n := 3)
  unfold maxCost
  rw [← mul_assoc]
  refine (mul_le_mul ht hd (discount_pos _).le (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hv' (pow_nonneg hp.le 21)]

theorem tail_small (ha : 2 ≤ A) (hh : 4608*(1+A) ≤ (h:ℝ)) :
    12 * maxCost A h ≤ exp (-(2*(h:ℝ))) := by
  have hp := pow_div_factorial_le_exp ((h:ℝ)/4) (by positivity) 3
  norm_num [Nat.factorial] at hp
  have ht : 12*(1+A*(h:ℝ)^2) ≤ exp ((h:ℝ)/4) := by
    linarith only [hp,mul_le_mul_of_nonneg_right hh (sq_nonneg (h:ℝ)),
      one_le_pow₀ (by linarith only [ha,hh] : 1 ≤ (h:ℝ)) (n := 2)]
  rw [maxCost,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ht (discount_pos _).le).trans_eq ?_
  rw [discount,← exp_add]
  congr 1
  ring

end Scheme

end LinearCycles.ListChoice
end
