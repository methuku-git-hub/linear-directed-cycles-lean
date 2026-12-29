module

public import LinearCycles.StatisticMovement

/-! Increasing the radius to eight times a shell index gains three inverse powers of that index. This will make all the retained corrections at a common root summable. -/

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

theorem psi_anti {u t : ℝ} (hu : 0 ≤ u) (ht : u ≤ t) : psi t ≤ psi u := by
  have hl := log_le_log (by positivity : 0 < 1+u) (add_le_add le_rfl ht)
  have hn := log_nonneg (by linarith : 1 ≤ 1+u)
  rw [psi,psi,exp_le_exp,neg_le_neg_iff]
  exact pow_le_pow_left₀ hn hl _

theorem psi_boost {t : ℝ} (ht : 2 ≤ t) : psi (8*t) ≤ psi t / t^3 := by
  have hp : 0 < t := by linarith
  have hl : log 5 + log (1+t) ≤ log (1+8*t) := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by linarith only [ht])
  have hn := log_nonneg (by linarith : 1 ≤ 1+t)
  have hm : log (1+t) + 3/2 ≤ log (1+8*t) := by linarith only [hl,log_five_gt_d9]
  have hh : t^3 = exp (3*log t) := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_log hp]
  rw [psi,psi,hh,← exp_sub,exp_le_exp]
  linarith only [log_le_log hp (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)),
    pow_le_pow_left₀ (by positivity) hm 2]

theorem root_series {J : Finset ℕ} {s : ℕ} (hs : 2 ≤ s) (hh : ∀ n ∈ J, s < n)
    (hc : 0 ≤ C) :
    (∑ n ∈ J, C * (n:ℝ) * psi (8*n)) ≤ C * psi s / s := by
  have h₀ : 1 ≤ s := by omega
  have hi : ∑ n ∈ J, 1 / (n:ℝ)^2 ≤ 1/(s:ℝ) := by
    rw [← sum_attach J (fun n => 1/(n:ℝ)^2)]
    simpa using Kernel.length_loss (len := fun j : ↥J => j.val)
      (w := fun j : ↥J => 1/(j.val:ℝ)^2) Subtype.val_injective h₀
        (fun j => hh _ j.property) (fun _ => le_rfl)
  have ht := mul_le_mul_of_nonneg_left hi (mul_nonneg hc (psi_range (u := s)).1.le)
  rw [Finset.mul_sum,mul_one_div] at ht
  refine le_trans (sum_le_sum fun n hn => ?_) ht
  have he : (s:ℝ) ≤ n := by exact_mod_cast (hh n hn).le
  have hu : 2 ≤ (n:ℝ) := by exact_mod_cast (hs.trans (hh n hn).le)
  have hp : 0 < (n:ℝ) := by linarith
  refine (mul_le_mul_of_nonneg_left ((psi_boost hu).trans
    (div_le_div_of_nonneg_right (psi_anti (Nat.cast_nonneg _) he) (by positivity)))
      (by positivity : 0 ≤ C * (n:ℝ))).trans_eq ?_
  field_simp

end Scheme

end LinearCycles.ListChoice
end
