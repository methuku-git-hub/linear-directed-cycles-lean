module

public import LinearCycles.EarlyCost
public import LinearCycles.ShortLengths

/-! Uniform sums of the information and geometric charges. The geometric
cutoff pays for the slot count before summing over lengths. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real
variable {α ε : ℝ} {m G C : ℕ}

def hazardScale (C n : ℕ) := 1 / (n:ℝ)^C

theorem late_nonneg (m C i : ℕ) : 0 ≤ late m (hazardScale C) i := by
  unfold late hazardScale; split <;> positivity

theorem square_tail (S : Finset ℕ) (hm : 1 ≤ m) (hs : ∀ i ∈ S, m < i) :
    ∑ i ∈ S, 1/(i:ℝ)^2 ≤ 1/(m:ℝ) := by
  have hu := Kernel.length_loss (len := fun i : S => i.val)
    (w := fun i : S => 1/(i.val:ℝ)^2) Subtype.val_injective hm
    (fun i => hs _ i.property) (fun _ => le_rfl)
  exact (sum_finset_coe (fun i : ℕ => 1/(i:ℝ)^2) S).symm.trans_le hu

theorem late_sum (N : ℕ) (hm : 1 ≤ m) (hc : 3 ≤ C) :
    ∑ i ∈ Icc 2 N, (i:ℝ) * late m (hazardScale C) i ≤ 1/(m:ℝ) := by
  let S := (Icc 2 N).filter (fun i => m < i)
  refine le_trans ?_ (square_tail S hm (fun _ hi => (mem_filter.mp hi).2))
  unfold S
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ≤ m
  · simp [hi,late,not_lt.mpr hi]
  have hh : 1 ≤ i := by omega
  have he : (1:ℝ) ≤ i := by exact_mod_cast hh
  have hp : 0 < (i:ℝ) := by linarith
  rw [late,ite_eq_right hi,ite_eq_left (not_le.mp hi),hazardScale]
  refine le_trans (b := (i:ℝ)*(1/(i:ℝ)^3)) ?_ (le_of_eq (by field_simp))
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ he hc)) hp.le

def tailCharge (α : ℝ) (G J : ℕ) :=
  J * 24 * (1000/α)^3 * exp (-(α*G)/1000)

theorem geometric_decay (ha : 0 < α) {i : ℕ} (hi : 1 ≤ i) (J : ℕ) :
    (i:ℝ)*geometryPrice α G J i ≤ tailCharge α G J * (1/(i:ℝ)^2) := by
  have hp : 0 < (i:ℝ) := by exact_mod_cast hi
  unfold geometryPrice tailCharge
  split
  next hg =>
    have hh : α*G ≤ α*i := mul_le_mul_of_nonneg_left (by exact_mod_cast hg) ha.le
    have hu := pow_div_factorial_le_exp (α*i/1000) (by positivity) 3
    norm_num [Nat.factorial] at hu
    have hv : exp (-(α*i)/1000) ≤ 6/(α*i/1000)^3 := by
      rw [neg_div,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
      linarith
    have ht : exp (-(α*i)/500) ≤ exp (-(α*G)/1000) * (6/(α*i/1000)^3) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (exp_pos _).le)
      rw [← exp_add,exp_le_exp]; linarith
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (by norm_num)) (Nat.cast_nonneg J)) hp.le) ?_
    field_simp
    linarith
  rw [mul_zero]; positivity

theorem geometric_sum (ha : 0 < α) (G J N : ℕ) :
    ∑ i ∈ Icc 2 N, (i:ℝ)*geometryPrice α G J i ≤ tailCharge α G J := by
  have hn : 0 ≤ tailCharge α G J := by unfold tailCharge; positivity
  refine (sum_le_sum fun i hi => geometric_decay (G := G) ha
    (le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hi).1) J).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_of_le_one_right hn
  simpa using square_tail (Icc 2 N) (by decide : 1 ≤ 1) (fun i hi => (mem_Icc.mp hi).1)

end LinearCycles.Pieces
end
