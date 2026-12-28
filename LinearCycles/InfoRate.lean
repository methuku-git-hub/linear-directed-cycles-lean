module

public import LinearCycles.BrokenJoins
public import LinearCycles.NestedRoot

/-! A tag above the nested threshold pays for polynomial losses and an exponential list, uniformly over all short intervening lengths. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}
variable {H L b d z m : ℕ} {p : Plan}

theorem nested_log (hb : 0 < b) (hB : 0 < B) (ht : t = cutRoot B R)
    (hr : 0 < R) (hz : 2 ≤ shortWindow b C t)
    (hu : (4*(C+12)*spliceDegree b C B)^2 ≤ shortWindow b C t) :
    log (ratioLimit R C) ≤ shortWindow b C t := by
  let z := shortWindow b C t
  let k := spliceDegree b C B
  have hl := log_root (t := z) hr ((nested_upper hb hB ht hz).trans_le
    (Nat.pow_le_pow_left (Nat.le_succ z) k)) (by omega)
  have hw : 4*((C:ℝ)+12)*k ≤ √(z:ℝ) := by
    rw [le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hu
  have hv := mul_le_mul_of_nonneg_right hw (sqrt_nonneg (z:ℝ))
  rw [← sq,sq_sqrt (by positivity)] at hv
  change log ((R:ℝ)^(C+12)) ≤ z
  rw [log_pow]
  push_cast
  change log R ≤ 4*k*√(z:ℝ) at hl
  linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (C:ℝ)+12)]

theorem info_rate {c : ℝ} (hr : 1 ≤ R) (hc : c ≤ R) (hz : 32 ≤ z) (hd : z^2 ≤ d)
    (hl : log (ratioLimit R C) ≤ (z:ℝ)) :
    8*(R:ℝ)^(C+1)*(c*(seamSaving d z*((R:ℝ)^2*(32*exp z)))) ≤ 1/(R:ℝ) := by
  have hp : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have h₁ : (z:ℝ)^2 ≤ d := by exact_mod_cast hd
  have h₂ : (32:ℝ) ≤ z := by exact_mod_cast hz
  have h₃ : 256+log (ratioLimit R C)+(2*(z:ℝ)+1-d)+z ≤ 0 := by nlinarith
  have h₄ : (256:ℝ) ≤ exp 256 := by linarith [add_one_le_exp (256:ℝ)]
  have h₅ : (R:ℝ)^(C+5) ≤ ratioLimit R C := pow_le_pow_right₀ hp (by omega)
  rw [le_div_iff₀ (by linarith : 0 < (R:ℝ))]
  unfold seamSaving
  calc
    _ ≤ 8*(R:ℝ)^(C+1)*((R:ℝ)*(exp (2*(z:ℝ)+1-d)*((R:ℝ)^2*(32*exp z))))*R := by gcongr
    _ = 256*(R:ℝ)^(C+5)*exp (2*(z:ℝ)+1-d)*exp z := by ring
    _ ≤ exp 256*exp (log (ratioLimit R C))*exp (2*(z:ℝ)+1-d)*exp z := by
      rw [exp_log (ratio_positive C hr)]
      gcongr
    _ ≤ 1 := by rw [← exp_add,← exp_add,← exp_add,exp_le_one_iff]; exact h₃

end LinearCycles.Pieces
end
