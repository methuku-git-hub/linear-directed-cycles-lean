module

public import LinearCycles.Crossing

/-! The exponential estimate for a weighted sum of simultaneous martingale
increments. All the numerical conditions here are local to one history. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open Real
open scoped Classical

variable {Ω : Type} [Fintype Ω] (p : Law Ω)
  {b C g θ α : ℝ}

theorem mgf (X : Ω → ℝ) (hX : ∀ y, p.mass y ≠ 0 → |X y| ≤ 2*b)
    (h0 : p.mean X = 0) (h1 : p.mean (fun y => |X y|) ≤ 2*C*g)
    (hb : 0 ≤ b) (hg : 0 ≤ g) (ht : 0 ≤ θ) (htb : θ*(2*b) ≤ 1) (ha : 4*C*b*θ ≤ α) :
    p.mean (fun y => exp (θ * (X y - α*g))) ≤ 1 := by
  have aux : p.mean (fun y => exp (θ * X y)) ≤ exp (θ * (α*g)) := by
    have e (y : Ω) (hy : p.mass y ≠ 0) :
        exp (θ * X y) ≤ 1 + θ * X y + (θ^2*(2*b)) * |X y| := by
      have hl : |θ * X y| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg ht]
        exact (mul_le_mul_of_nonneg_left (hX y hy) ht).trans htb
      have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hl)
      have he : (θ*X y)^2 ≤ θ^2*(2*b) * |X y| := by
        rw [mul_pow,mul_assoc,← sq_abs (X y),sq |X y|]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hX y hy) (abs_nonneg _)) (sq_nonneg _)
      linarith
    refine (p.mono_support e).trans ?_
    rw [plus,plus,scale,scale,mean_const,h0,mul_zero,add_zero]
    have hh := mul_le_mul_of_nonneg_left h1 (show 0 ≤ θ^2 * (2*b) by positivity)
    have hk := mul_le_mul_of_nonneg_left ha (mul_nonneg ht hg)
    linarith [Real.add_one_le_exp (θ * (α*g))]
  have e (y : Ω) : exp (θ * (X y - α*g)) = exp (θ * X y) * (exp (θ * (α*g)))⁻¹ := by
    rw [mul_sub,exp_sub,div_eq_mul_inv]
  simp_rw [e]
  rw [scale_right,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  exact aux

variable {ν : Type} [Fintype ν]

theorem mgf_sum (d : ν → Ω → ℝ) (k r : ν → ℝ)
    (hk : ∀ i, |k i| ≤ 2) (hr : ∀ i, 0 ≤ r i)
    (h0 : ∀ i, p.mean (d i) = 0)
    (h1 : ∀ i, p.mean (fun y => |d i y|) ≤ C*r i)
    (h2 : ∀ y, p.mass y ≠ 0 → ∑ i, |d i y| ≤ b)
    (hb : 0 ≤ b) (ht : 0 ≤ θ) (htb : θ*(2*b) ≤ 1) (ha : 4*C*b*θ ≤ α) :
    p.mean (fun y => exp (θ * ((∑ i, k i * d i y) - α * ∑ i, r i))) ≤ 1 := by
  have he (y : Ω) : |∑ i, k i * d i y| ≤ 2 * ∑ i, |d i y| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hk i) (abs_nonneg _)
  apply p.mgf _ _ _ _ hb (Finset.sum_nonneg fun i _ => hr i) ht htb ha
  · exact fun y hy => (he y).trans (mul_le_mul_of_nonneg_left (h2 y hy) (by norm_num))
  · rw [Law.sum]
    simp [scale,h0]
  refine (p.mono he).trans ?_
  rw [scale,Law.sum,mul_assoc,Finset.mul_sum _ _ C]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h1 i)) (by norm_num : (0:ℝ) ≤ 2)

end LinearCycles.Law
end
