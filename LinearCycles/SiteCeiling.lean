module

public import LinearCycles.SharedRows

/-! Convert the comparison estimate to explicit bounds at the base radius and beyond it. -/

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

def multiplier (S : Scheme V) := exp (2*(S.base:ℝ)+10)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem multiplier_one (S : Scheme V) : 1 ≤ S.multiplier := one_le_exp_iff.mpr (by positivity)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem ceiling_exp (hB : B.Admissible) (S : Scheme V) (a : V × V) :
    S.ceiling B a ≤ B.unit * exp (11-4*S.gap a+(S.radius a:ℝ)/32) := by
  have hh : 9*exp 3 ≤ exp 11 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (by linarith only [add_one_le_exp 8] : (9:ℝ) ≤ exp 8) (exp_pos 3).le) ?_
    rw [← exp_add]
    norm_num
  have hu := hB.1
  unfold ceiling normal scale
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ B.unit * exp (-(4*S.gap a)))) (exp_pos ((S.radius a:ℝ)/32)).le).trans_eq ?_
  rw [mul_assoc B.unit,← exp_add,mul_assoc B.unit,← exp_add]
  congr 2
  ring

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem base_ceiling (hB : B.Admissible) (v : V) (hz : S.metric.dist v z ≤ (S.base:ℝ)) :
    S.ceiling B (v,v) ≤ B.unit * S.multiplier * exp (-S.metric.dist v z) := by
  refine (ceiling_exp hB S (v,v)).trans ?_
  rw [multiplier,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hB.1.le
  rw [self_gap,radius,ite_eq_left rfl,exp_le_exp]
  have hl : 16 ≤ (S.base:ℝ) := by exact_mod_cast S.large
  linarith

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem pair_ceiling (hB : B.Admissible) (ha : (S.base:ℝ) < S.gap a) :
    S.ceiling B a ≤ B.unit * exp (-(3*S.gap a)) := by
  refine (ceiling_exp hB S a).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB.1.le)
  have hl : 16 ≤ (S.base:ℝ) := by exact_mod_cast S.large
  linarith only [hl,ha,(pair_range ha).2]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem pair_decay (hB : B.Admissible) (ha : (S.base:ℝ) < S.gap a) :
    S.ceiling B a ≤ B.unit * S.multiplier * exp (-S.gap a) := by
  refine (pair_ceiling hB ha).trans (mul_le_mul
    (le_mul_of_one_le_right hB.1.le S.multiplier_one) (exp_le_exp.mpr ?_) (exp_pos _).le
    (mul_nonneg hB.1.le (exp_pos _).le))
  linarith only [ha,Nat.cast_nonneg (α := ℝ) S.base]

end Scheme

end LinearCycles.ListChoice
end
