module

public import LinearCycles.TangentPairs

/-! The factor cap gives a weight bound for the tangent, also controlling distant pairs beyond the horizon. -/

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

def inflation (S : Scheme V) (N : ℕ) := (N:ℝ)^42 * exp (4*S.horizon)

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem gap_le (ha : S.valid a) : S.gap a ≤ S.horizon := by
  rcases ha with he | h'
  · rw [gap,he,S.metric.self]
    unfold horizon
    positivity
  exact h'.2

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem inflate (ha : S.valid a) (hu : 1 ≤ B.unit*(N:ℝ)^12) :
    (N:ℝ)^30 ≤ S.inflation N * S.normal B a := by
  have hg : 1 ≤ exp (4*S.horizon) * S.scale a := by
    rw [scale,← exp_add,one_le_exp_iff]
    linarith only [gap_le ha]
  have hh := mul_le_mul hu hg zero_le_one (zero_le_one.trans hu)
  rw [one_mul] at hh
  refine le_trans (le_mul_of_one_le_right (by positivity : 0 ≤ (N:ℝ)^30) hh) ?_
  unfold inflation normal
  exact le_of_eq (by ring)

omit [DecidableEq I] in
theorem tangent_cap (hc : S.Affordable D B W N) (hB : B.Admissible)
    (hW : ∀ q, 0 ≤ W q) (hn : 0 < (N:ℝ)) (hu : 1 ≤ B.unit*(N:ℝ)^12)
    (ha : S.member D a q) : S.tangent D B W a q ≤ S.inflation N * W q := by
  have hl := load_nn hB hW S D a
  have hx := normal_pos hB S a
  have hi : 0 ≤ S.inflation N := by unfold inflation; positivity
  rw [tangent,div_le_iff₀ (by positivity),← mul_assoc]
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hi (hW q)) hx.le)
    (le_add_of_nonneg_right hl))
  exact (compare_cap hc hW hn ha).trans
    ((mul_le_mul_of_nonneg_left (inflate ha.1 hu) (hW q)).trans_eq (by ring))

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem inflate_far (hn : 0 < (N:ℝ)) (hl : 2*log N ≤ S.horizon) :
    S.inflation N * exp (-(100*S.horizon)) ≤ exp (-(70*S.horizon)) := by
  have he : (N:ℝ)^42 = exp (42 * log N) := by
    rw [← exp_log (pow_pos hn 42),log_pow]
    push_cast
    rfl
  rw [inflation,he,← exp_add,← exp_add,exp_le_exp]
  have h₀ : 0 ≤ S.horizon := by unfold horizon; positivity
  linarith

omit [DecidableEq I] in
theorem tangent_far (hc : S.Affordable D B s.item N) (hB : B.Admissible) (hn : 0 < (N:ℝ))
    (hu : 1 ≤ B.unit*(N:ℝ)^12) (hl : 2*log N ≤ S.horizon)
    (hf : S.FarBound D s) (hd : S.horizon < S.metric.dist a.1 z) :
    ∑ q ∈ S.visiting D a z, S.tangent D B s.item a q ≤ exp (-(70*S.horizon)) := by
  have hi : 0 ≤ S.inflation N := by unfold inflation; positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ((visited_mass D s S a z).trans
    (hf _ _ hd)) hi).trans (inflate_far hn hl))
  rw [Finset.mul_sum]
  exact sum_le_sum fun q hq => tangent_cap hc hB (fun _ => s.nonneg _ _) hn hu
    (mem_rows.mp (mem_filter.mp hq).1)

end Scheme

end LinearCycles.ListChoice
end
