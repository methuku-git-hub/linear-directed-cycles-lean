module

public import LinearCycles.ReturnCost

/-! After all exponents are fixed the cost controls even two individual slot probabilities at the smallest retained level. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
variable {s} {v v' : V}
open Guards Cuts Extraction Encounters Sampling.Returns

open Filter Sites
variable {N D : ℕ}

def returnCut (N D : ℕ) := (cutoff N (3*D))^2

theorem returnCut_pos (hn : 0 < N) (D : ℕ) : 0 < returnCut N D := by
  unfold returnCut cutoff
  positivity

structure ReturnScale (α : ℝ) (C u D N : ℕ) : Prop where
  large : 16 ≤ N
  spread : spreadConstant u (u^60) C α ≤ N
  decay : 8192*(N:ℝ)^200 * ((N:ℝ)^191 * returnFactor α C N) ≤ returnCut N D / N

theorem return_power (ha : 0 < α) (C k : ℕ) :
    ∀ᶠ N : ℕ in atTop, 8192*(N:ℝ)^k * returnFactor α C N ≤ 1 := by
  have hp := returnSlope_pos ha C
  filter_upwards [exp_power (by norm_num : (0:ℝ) < 1/2) 8192 k,
    scale_compare (returnSlope α C)⁻¹ (by norm_num : (1:ℝ)/2 < 1)] with N hh hn
  rw [rpow_one,inv_mul_le_iff₀ hp] at hn
  rw [returnFactor,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  exact hh.trans (exp_le_exp.mpr hn)

theorem return_scale (ha : 0 < α) (C u D : ℕ) :
    ∀ᶠ N in atTop, ReturnScale α C u D N := by
  filter_upwards [eventually_ge_atTop 16,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (spreadConstant u (u^60) C α)),
    return_power ha C (200+191+3*D*2+1)] with N hN hS hd
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine ⟨hN,hS,?_⟩
  rw [returnCut,cutoff,inv_pow,le_div_iff₀ hn,← one_div,le_div_iff₀ (by positivity)]
  rw [pow_add,pow_add,pow_add,pow_mul (N:ℝ) (3*D),pow_one] at hd
  convert hd using 1
  ring

theorem ReturnScale.four (h : ReturnScale α C u D N) : 4 ≤ (N:ℝ) := by
  have := h.large
  exact_mod_cast (show 4 ≤ N by omega)

theorem ReturnScale.bound (h : ReturnScale α C u D N) {p n : ℝ} (hp : 0 ≤ p) (hn : 0 ≤ n) :
    8192*p*(N:ℝ)^200 * (n * ((N:ℝ)^191 * returnFactor α C N)) ≤
      (p*n / N) * returnCut N D := by
  convert mul_le_mul_of_nonneg_left h.decay (mul_nonneg hp hn) using 1 <;> ring

end Selection

end LinearCycles.Pieces
end
