module

public import LinearCycles.InfluenceMaximum

/-! The square-root separation of successive logarithms bounds the total mass entering from smaller indices. -/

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

theorem cost_at_least_one (h : ℕ) : 1 ≤ scaleCost h :=
  one_le_inv₀ (pow_pos psi_range.1 _) |>.mpr (pow_le_one₀ psi_range.1.le psi_range.2)

theorem psi_eighth {t : ℝ} (ht : exp 8 ≤ t) : t^8 * psi t ≤ 1 := by
  have hp := (exp_pos 8).trans_le ht
  have hh := (le_log_iff_exp_le hp).mpr ht
  have hu : log t ≤ log (1+t) := log_le_log hp (le_add_of_nonneg_left zero_le_one)
  have he : t^8 = exp (8 * log t) := by
    rw [show (8:ℝ) = ↑(8:ℕ) by norm_num,exp_nat_mul,exp_log hp]
  rw [he,psi,← exp_add,exp_le_one_iff]
  nlinarith only [hu,hh]

theorem small_indices (hh : exp 8 ≤ (h:ℝ)) (hl : psi h ≤ psi l ^ 4) :
    (h:ℝ)^4 * scaleCost l * psi h ≤ 1 := by
  have hp := (psi_range (u := l)).1
  have ht : ((h:ℝ)^4 * psi h)^2 ≤ (psi l ^ 2)^2 := by
    linarith only [hl,mul_le_mul_of_nonneg_right (psi_eighth hh) (psi_range (u := h)).1.le]
  have he : (h:ℝ)^4 * psi h ≤ psi l ^ 2 := le_of_sq_le_sq ht (sq_nonneg _)
  rw [scaleCost,mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact he

theorem sum_polynomial (ha : 2 ≤ A) (hh : 24*A*(1+A) ≤ (h:ℝ)) (hl : l < h) :
    24 * sumCost A (A*h) l ≤ (h:ℝ)^4 * scaleCost l := by
  have hp : 0 < A := by linarith only [ha]
  have ht : 1 ≤ (h:ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hq := scale_pos l
  have he : 1+A*(l:ℝ)^2 * scaleCost l ≤ (1+A)*(h:ℝ)^2 * scaleCost l := by
    have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_le.mpr hl.le) 2)
      (mul_nonneg hp.le hq.le)
    linarith only [hi,one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht (n := 2)) (cost_at_least_one l)]
  unfold sumCost
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A*(h:ℝ)),
    mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (h:ℝ)^3 * scaleCost l)]

theorem sum_small (ha : 2 ≤ A) (hh : 24*A*(1+A) ≤ (h:ℝ)) (ht : exp 8 ≤ (h:ℝ))
    (hl : l < h) (he : psi h ≤ psi l ^ 4) :
    24 * sumCost A (A*h) l ≤ scaleCost h * psi h := by
  have hp := (psi_range (u := h)).1
  refine (sum_polynomial ha hh hl).trans ?_
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc (scaleCost h),← sq,show scaleCost h = (psi h ^ 2)⁻¹ from rfl,inv_mul_cancel₀ (by positivity)]
  exact small_indices ht he

end Scheme

end LinearCycles.ListChoice
end
