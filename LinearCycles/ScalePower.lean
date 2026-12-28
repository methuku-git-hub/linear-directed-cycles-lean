module

public import LinearCycles.Junction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Power bounds uniform in the order, allowing arbitrarily small fixed positive exponents. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Kernel Real Filter
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {e : V} {u r : ℕ}

theorem exp_power {γ : ℝ} (hγ : 0 < γ) (C : ℝ) (k : ℕ) :
    ∀ᶠ R : ℕ in atTop, C * (R:ℝ)^k ≤ exp ((R:ℝ)^γ) := by
  have h := (tendsto_exp_div_rpow_atTop ((k:ℝ)/γ)).comp
    ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually (eventually_ge_atTop C), eventually_ge_atTop 1] with R hR hr
  change C ≤ exp ((R:ℝ)^γ) / ((R:ℝ)^γ)^((k:ℝ)/γ) at hR
  have hp : 0 < (R:ℝ) := by exact_mod_cast hr
  rw [← Real.rpow_mul hp.le,mul_div_cancel₀ _ hγ.ne',Real.rpow_natCast] at hR
  exact (le_div_iff₀ (by positivity)).mp hR

theorem piece_range {R : ℕ} (hu : 10 ≤ u) (hR : u^40 ≤ 4*R) :
    let s := R * (2 + u^60)
    s + s + s ≤ R^4 := by
  have hp : 1 ≤ u := by omega
  have hh : 10^10 ≤ u^40 := le_trans (Nat.pow_le_pow_left hu 10)
    (Nat.pow_le_pow_right hp (by decide))
  have hm : u^60 ≤ (u^40)^2 := by rw [← pow_mul]; exact Nat.pow_le_pow_right hp (by decide)
  have ha : 3 * (2 + u^60) ≤ R^3 := by
    have hr : 100 ≤ R := by omega
    nlinarith [Nat.pow_le_pow_left hR 2,
      Nat.mul_le_mul_right (R^2) hr,show 1 ≤ R^2 from Nat.one_le_pow _ _ (by omega)]
  dsimp
  exact le_trans (by ring_nf; exact le_rfl : _ ≤ R*(3*(2+u^60)))
    ((Nat.mul_le_mul_left R ha).trans_eq (by ring))

theorem local_growth {R : ℕ} (hr : 100 ≤ R) (ht : VertexTransitive X)
    (hg : growth X e 1 ≤ 6*(R:ℝ)) :
    growth (undirected X) e (100*R^4) ≤ (R:ℝ)^7 := by
  refine (growth_degree ht e _).trans ?_
  have hp : (100:ℝ) ≤ R := by exact_mod_cast hr
  have hl : log 2 + growth X e 1 ≤ 7*(R:ℝ) := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  push_cast
  have hh : (700:ℝ) ≤ (R:ℝ)^2 := by nlinarith
  calc
    _ ≤ 100*(R:ℝ)^4 * (7*R) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 700*(R:ℝ)^5 := by ring
    _ ≤ (R:ℝ)^2*(R:ℝ)^5 := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

end LinearCycles
end
