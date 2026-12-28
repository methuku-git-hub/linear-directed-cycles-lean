module

public import LinearCycles.PathMask

/-! Sample a retained outcome conditional on its endpoints. An impossible pair gives the empty outcome. For an admissible pair the density cost is at most two. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

namespace Paths
variable (P : Paths X K A)

def bridge (u v : V) : Law (Option A) where
  mass
    | none => if P.total u v = 0 then 1 else 0
    | some z => P.value u v z / P.total u v
  nonneg := by
    rintro (_|z)
    · change (0:ℝ) ≤ if P.total u v = 0 then 1 else 0
      split <;> norm_num
    exact div_nonneg (P.nonneg _ _ _) (P.total_nn _ _)
  norm := by
    rw [Fintype.sum_option,← Finset.sum_div]
    change (if P.total u v = 0 then (1:ℝ) else 0) + P.total u v / P.total u v = 1
    by_cases h : P.total u v = 0 <;> simp [h]

theorem realized (hu : K u v ≠ 0) (hr : ¬P.rejected u u v)
    {z : Option A} (hz : (P.bridge u v).mass z ≠ 0) :
    ∃ a, z = some a ∧ 0 < P.value u v a := by
  have he : K u v/2 ≤ P.total u v := le_of_not_gt hr
  have hp := (half_pos (lt_of_le_of_ne (P.st.nonneg u v) (Ne.symm hu))).trans_le he
  cases z with
  | none => exact False.elim (hz (ite_eq_right hp.ne'))
  | some a => exact ⟨a,rfl,lt_of_le_of_ne (P.nonneg _ _ _) (Ne.symm (div_ne_zero_iff.mp hz).1)⟩

def extend (f : A → ℝ) : Option A → ℝ
  | none => 0
  | some z => f z

theorem bridge_mean (u v : V) (f : A → ℝ) :
    (P.bridge u v).mean (extend f) = P.measure f u v / P.total u v := by
  rw [Law.mean,Fintype.sum_option]
  simp only [extend,bridge,mul_zero,zero_add,div_mul_eq_mul_div,← Finset.sum_div,measure]

theorem bridge_cost (hr : ¬P.rejected u u v) {f : A → ℝ} (hf : ∀ z, 0 ≤ f z) :
    K u v * (P.bridge u v).mean (extend f) ≤ 2*P.measure f u v := by
  rw [bridge_mean]
  have hn := P.measure_nn hf u v
  rcases (P.total_nn u v).eq_or_lt with he|hp
  · rw [← he,div_zero,mul_zero]
    positivity
  rw [← mul_div_assoc,div_le_iff₀ hp]
  have hu : K u v/2 ≤ P.total u v := le_of_not_gt hr
  linarith only [mul_le_mul_of_nonneg_right hu hn]

end Paths

end LinearCycles.Sampling
end
