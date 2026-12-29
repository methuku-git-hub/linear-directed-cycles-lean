module

public import LinearCycles.ColorTest

/-! A two percent error bound for a list of a single color, measured in units of its full allowance. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {I J V : Type} (U : I → Finset J) {n k : ℕ} {f : I → ℝ} {a b r μ M : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ a, Fintype (Ω a)]
  (P : ∀ a, Law (Ω a)) (C : ∀ a, Ω a → Prop) (M : Finset ι)

theorem color_accuracy {T : ℝ} (ht : 0 < T) (he : expected P C M ≤ T) :
    (independent P).prob (fun x => T/50 <
      |((observed C M x).card : ℝ) - expected P C M|) ≤
      2*exp (-(T/50000)) := by
  let f := valAt C M
  have hf (a) (y : Ω a) : 0 ≤ f a y := by unfold f valAt flag; split_ifs <;> norm_num
  have hg (a) (y : Ω a) : f a y ≤ 1 := by unfold f valAt flag; split_ifs <;> norm_num
  have hv : 2*1*(∑ a, (P a).mean (f a)) ≤ 2*T := by
    unfold f; rw [sample_mean, mul_one]; linarith
  have ht' := osc_two_sided P (sum_osc f hf) hg (by norm_num) hv
    (by positivity) (by positivity : 0 < T/50)
  rw [sum_mean,show (∑ i, (P i).mean (f i)) = _ from sample_mean P C M] at ht'
  simp_rw [show ∀ x : ∀ i, Ω i, (∑ i, f i (x i)) = _ from sample_sum C M] at ht'
  apply ht'.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg T]

end LinearCycles.Allocation
end
