module

public import LinearCycles.CutEntropy

/-! Concrete tolerances for the averaged row difference. The bound
on the exceptional mass is stated before normalizing by the random cut. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

theorem sufficient {a z b v : ℝ} {u : ℕ}
    (hu : 0 < u) (hz : 0 < z)
    (he : b ≤ 1/10^20*(u*z))
    (hv : u*(3+v) ≤ 1/10^8*z)
    (h : 1/10^9*(u*(z*a)) ≤
      2 * (b + z * (u * (2*(1/10^9)^2))) + 1/10^9*(u*(2*(u*(3+v))))) :
    a ≤ 1/10^6 := by
  apply le_of_mul_le_mul_left _ (show 0 < u*z by positivity)
  have ht := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg u)
  linarith [show 0 ≤ u*z by positivity]

variable {A : Type} [Fintype A] (P : Law A) (F : A → ℕ → ℝ)
  {n u : ℕ} {Q R' : ℕ → Law A}
open Info

theorem entropy_small (hd : 0 < d) (hc : 0 ≤ c) (hu : n+u = L+1) (hR : 0 ≤ R)
    (hb : ∀ i < n,
      let Y := scores F c
      let H := weighted P Y L d i
      cost H.mass (Q i).mass + cost H.mass (R' i).mass ≤
        R + 2 * log (1 / wbar P Y L d i) + H.mean (fun x => F x i - F x (i+u)))
    (h₁ : R + 2*(1+log ((L+1:ℝ)/Z P (scores F c) L d)) + c*u ≤ 1/10^21 * u)
    (h₂ : d ≤ 1/10^21 * Z P (scores F c) L d) :
    totalInfo P (scores F c) Q R' L d n ≤ 1/10^20 * (u * Z P (scores F c) L d) := by
  have hz := Z_pos P (scores F c) L d
  have he := information_budget P F hd hc hu hR hb
  dsimp only at he
  linarith [mul_le_mul_of_nonneg_left h₁ hz.le,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg u),
    show 0 ≤ u * Z P (scores F c) L d by positivity]

theorem shift_small (Y : A → ℕ → ℝ) (hd : 0 < d) (hR : 0 ≤ R)
    (b : ℝ) (h₁ : L * P.prob (fun x => ¬good Y L R b x) ≤ 1)
    (h₂ : (u:ℝ) ≤ 1/10^10 * Z P Y L d) (h₃ : u*R ≤ 1/10^10 * d) :
    u*(3+P.mean (expense Y L d)) ≤ 1/10^8 * Z P Y L d := by
  have hz := Z_pos P Y L d
  have he := expense_mean P Y hd hR L b
  apply le_of_mul_le_mul_left _ hd
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg u),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ u*d by positivity),
    mul_le_mul_of_nonneg_left h₂ hd.le,mul_le_mul_of_nonneg_right h₃ hz.le,mul_pos hd hz]

end LinearCycles.Cuts
end
