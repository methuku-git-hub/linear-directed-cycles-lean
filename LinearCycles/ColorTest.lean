module

public import LinearCycles.Deletion
public import LinearCycles.Simultaneous

/-! The activation count for a color on a specified list of arcs. Each
arc variable may include endpoint data and a collection of turn seeds. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J] {Ω : J → Type} [∀ a, Fintype (Ω a)]
  (P : ∀ a, Law (Ω a)) (C : ∀ a, Ω a → Prop) (M : Finset J)

def observed (x : ∀ a, Ω a) := M.filter fun a => C a (x a)
def expected := ∑ a ∈ M, (P a).prob (C a)
def valAt (a : J) (y : Ω a) : ℝ := if a ∈ M then flag (C a) y else 0

omit [∀ a, Fintype (Ω a)] in
theorem sample_sum (x : ∀ a, Ω a) :
    (∑ a, valAt C M a (x a)) = ((observed C M x).card : ℝ) := by
  rw [observed,← nsmul_one (A := ℝ),← sum_const,sum_filter]
  unfold valAt
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rfl

theorem sample_mean :
    ∑ a, (P a).mean (valAt C M a) = expected P C M := by
  unfold expected
  conv_rhs => rw [← univ_inter M,← filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a ∈ M
  · rw [ite_eq_left ha]
    unfold valAt
    simp only [ha,ite_true]
    rfl
  rw [ite_eq_right ha]
  unfold valAt
  simp [ha]

omit [Fintype J] [DecidableEq J] [∀ a, Fintype (Ω a)] in
theorem color_local (x y : ∀ a, Ω a) (h : Agree M x y) :
    observed C M x = observed C M y := by
  ext a
  simp only [observed,mem_filter]
  exact and_congr_right fun ha => by rw [h a ha]

theorem concentration {T : ℝ} (ht : 0 < T) (he : expected P C M ≤ T) :
    (independent P).prob (fun x => T/25 <
      |((observed C M x).card : ℝ) - expected P C M|) ≤
      2*exp (-(T/10000)) := by
  let f := valAt C M
  have hf (a) (y : Ω a) : 0 ≤ f a y := by unfold f valAt flag; split_ifs <;> norm_num
  have hg (a) (y : Ω a) : f a y ≤ 1 := by unfold f valAt flag; split_ifs <;> norm_num
  have hv : 2*1*(∑ a, (P a).mean (f a)) ≤ 2*T := by
    unfold f; rw [sample_mean, mul_one]; linarith
  have ht' := osc_two_sided P (sum_osc f hf) hg (by norm_num) hv
    (by positivity) (by positivity : 0 < T/25)
  rw [sum_mean,show (∑ i, (P i).mean (f i)) = _ from sample_mean P C M] at ht'
  simp_rw [show ∀ x : ∀ i, Ω i, (∑ i, f i (x i)) = _ from sample_sum C M] at ht'
  apply ht'.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg T]

end LinearCycles.Allocation
end
