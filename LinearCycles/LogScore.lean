module

public import LinearCycles.Affordable

/-! Bound the normalized comparison weight times the negative energy. This also covers an empty test with no surviving row to give a score bound. -/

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

theorem log_control {x y e : ℝ} (hx : 0 ≤ x) (hs : log (1+x) - log 3 - y < 1)
    (he : 2*y - 1 ≤ e) : x * exp (-e) ≤ 9 * exp 3 := by
  have ht : exp (2*log (1+x) - e) ≤ exp (2*log 3 + 3) :=
    exp_le_exp.mpr (by linarith only [hs,he])
  have he₂ (a : ℝ) : exp (2*a) = exp a ^ 2 := by rw [two_mul,exp_add,pow_two]
  rw [exp_sub,exp_add,he₂,he₂,exp_log (by positivity : 0 < 1+x),
    exp_log (by norm_num : (0:ℝ) < 3)] at ht
  rw [exp_neg,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_right (by nlinarith : x ≤ (1+x)^2) (exp_pos e).le).trans
    (ht.trans_eq (by norm_num))

omit [DecidableEq I] in
theorem damped_load (hc : S.Affordable D B W N) (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q)
    (a : V × V) : S.load D B W a * exp (-S.energy B.signal a) ≤ 9 * exp 3 := by
  by_cases he : ∃ q ∈ S.rows D a, 0 < W q
  · obtain ⟨q,hq,hp⟩ := he
    exact log_control (load_nn hB hW S D a) (hc.score_lt hp (mem_rows.mp hq)) (S.energy_lower _ _)
  have hz : S.mass D a (S.compare D B W a) = 0 := by
    refine sum_eq_zero fun q hq => ?_
    have hu : W q = 0 := le_antisymm (le_of_not_gt fun hv => he ⟨q,hq,hv⟩) (hW q)
    rw [compare,hu,zero_mul]
  rw [load,hz,zero_div,zero_mul]
  positivity

def ceiling (S : Scheme V) (B : Board V) (a : V × V) :=
  S.normal B a * (9 * exp 3) * exp ((S.radius a:ℝ)/32)

omit [DecidableEq I] in
theorem compare_sum (hc : S.Affordable D B W N) (hB : B.Admissible) (hW : ∀ q, 0 ≤ W q)
    (a : V × V) :
    S.mass D a (S.compare D B W a) * exp ((S.radius a:ℝ)/32 - S.energy B.signal a)
      ≤ S.ceiling B a := by
  have hn := normal_pos hB S a
  have hh := damped_load hc hB hW a
  rw [load,div_mul_eq_mul_div,div_le_iff₀ hn] at hh
  rw [sub_eq_add_neg,add_comm,exp_add,← mul_assoc,ceiling,mul_comm (S.normal B a)]
  exact mul_le_mul_of_nonneg_right hh (exp_pos _).le

end Scheme

end LinearCycles.ListChoice
end
