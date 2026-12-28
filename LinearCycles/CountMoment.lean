module

public import LinearCycles.MultipleBlocks

/-! Expand the exponential moment for a finite collection of tests.
The cost of an arbitrary prescribed subset need only decay exponentially in its size. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

open Real
variable {A B : Type} [Fintype A] [Fintype B] {P : Law A}
variable {S : Finset ℕ} {f : A → ℕ → ℝ} {p K : ℝ} {l n : ℕ}

theorem half_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : exp (x/2) ≤ 1+x := by
  rw [← neg_neg (x/2),exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-(x/2)))
    (by linarith : (0:ℝ) ≤ 1+x)
  nlinarith

theorem product_moment
    (h : ∀ T ⊆ S, P.mean (fun x => ∏ i ∈ T, f x i) ≤ K*p^T.card) :
    P.mean (fun x => ∏ i ∈ S, (1 + f x i)) ≤ K*(1+p)^S.card := by
  simp_rw [prod_one_add,P.sum]
  have he : (1+p)^S.card = ∑ t ∈ S.powerset, p^t.card := by
    simpa using prod_one_add (f := fun _ => p) S
  rw [he,Finset.mul_sum]
  exact sum_le_sum fun t ht => h t (mem_powerset.mp ht)

theorem count_moment (hk : 0 ≤ K) (hp : 0 ≤ p)
    (hf : ∀ x i, 0 ≤ f x i ∧ f x i ≤ 1)
    (h : ∀ T ⊆ S, P.mean (fun x => ∏ i ∈ T, f x i) ≤ K*p^T.card) :
    P.mean (fun x => exp (∑ i ∈ S, (f x i/2-p))) ≤ K := by
  have he (x) : exp (∑ i ∈ S, (f x i/2-p)) =
      (∏ i ∈ S, exp (f x i/2)) / (exp p)^S.card := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,exp_sub,exp_nat_mul,exp_sum]
  simp_rw [he,div_eq_mul_inv,P.scale_right]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  refine le_trans ?_ ((product_moment h).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp p]) _) hk))
  exact P.mono fun x => prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    fun i _ => half_exp (hf x i).1 (hf x i).2

theorem mean_log (P : Law A) {u : A → ℝ} (hk : 0 < K)
    (h : P.mean (fun x => exp (u x)) ≤ K) : P.mean u ≤ log K := by
  have ht : P.mean (fun x => u x - log K + 1) ≤ P.mean (fun x => exp (u x-log K)) :=
    P.mono fun x => add_one_le_exp _
  simp_rw [P.plus,P.minus,P.mean_const,exp_sub,exp_log hk,div_eq_mul_inv,P.scale_right] at ht
  have hh : P.mean (fun x => exp (u x))*K⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hk,one_mul]; exact h
  linarith

end LinearCycles.Intervals
end
