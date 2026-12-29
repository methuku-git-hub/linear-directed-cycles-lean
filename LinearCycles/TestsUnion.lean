module

public import LinearCycles.BidCount
public import LinearCycles.ManyHits

/-! A finite union estimate with the prefactor from the two-sided count tail. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law
variable {Ω I : Type} [Fintype Ω] {H D T : ℝ}

theorem pow_card (A : Finset I) : (A.powerset.card:ℝ) ≤ exp A.card := by
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) he A.card

theorem tests_union (p : Law Ω) (M : Finset I) (B : Ω → Prop) (A : I → Ω → Prop)
    (hc : ∀ x, B x → ∃ i ∈ M, A i x)
    (hp : ∀ i ∈ M, p.prob (A i) ≤ 2*exp (-T))
    (hm : (M.card:ℝ) ≤ exp D) (ht : D+1+H ≤ T) : p.prob B ≤ exp (-H) := by
  refine (Mix.union_cost p M B A _ hc hp).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine le_trans (mul_le_mul hm (mul_le_mul_of_nonneg_right he (exp_pos _).le)
    (by positivity) (exp_pos _).le) ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

end LinearCycles.Cascade
end
