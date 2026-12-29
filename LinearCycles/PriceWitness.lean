module

public import LinearCycles.WitnessRange
public import LinearCycles.ExitBinomial

/-! A covering count using real bounds and a uniform exponential bound on the number of rooted sets for a fixed list. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

variable {I J : Type} {A : Finset I} {B : Finset J} {R Q : ℝ}

theorem real_price (P : I → J → Prop)
    (ha : ∀ i ∈ A, ∃ j ∈ B, P i j)
    (hb : ∀ j ∈ B, ((A.filter fun i => P i j).card:ℝ) ≤ R) :
    (A.card:ℝ) ≤ B.card * R := by
  let f j := A.filter fun i => P i j
  have hs : A ⊆ B.biUnion f := by
    intro i hi
    obtain ⟨j,hj,hij⟩ := ha i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,hij⟩⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  exact hh.trans ((sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem exp_price (P : I → J → Prop)
    (ha : ∀ i ∈ A, ∃ j ∈ B, P i j)
    (hc : (B.card:ℝ) ≤ exp Q)
    (hb : ∀ j ∈ B, ((A.filter fun i => P i j).card:ℝ) ≤ exp R) :
    (A.card:ℝ) ≤ exp (Q+R) := by
  rw [exp_add]
  exact (real_price P ha hb).trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)

theorem rooted_exp (hd : ∀ x, (N x).card ≤ d)
    (hr : 3*(3*10^12+(d:ℝ)) ≤ exp R) (hc : (C.card:ℝ) ≤ 3*10^12*k)
    (D : Finset (Finset E)) (hh : ∀ W ∈ D, W.card = k ∧ Rooted N C W) :
    (D.card:ℝ) ≤ exp (R*k) := by
  have ht : ((C.card + d*k:ℕ):ℝ) ≤ (3*10^12+(d:ℝ))*k := by
    push_cast
    linarith only [hc]
  refine (Nat.cast_le.mpr (rooted_choose hd _ C k D le_rfl hh)).trans
    ((Tour.Mix.choose_cost _ _ (by positivity) ht).trans ?_)
  rw [mul_comm R,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) hr _

end LinearCycles.Cascade
end
