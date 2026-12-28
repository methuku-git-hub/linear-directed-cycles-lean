module

public import LinearCycles.ChosenWalk

/-! Retain a fixed positive exponential rate in the selected terminal length when absorbing the polynomial cost of conditioning. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}
variable {H L b d z m : ℕ} {p : Plan}
variable {u : ℕ} {ht : VertexTransitive X} {w : Edge X → ℝ} {idx : Candidate V u}

def linearRate (α : ℝ) (C : ℕ) := α / (200*(2*(C:ℝ)+10))

theorem linearRate_pos (C : ℕ) (ha : 0 < α) : 0 < linearRate α C := by
  unfold linearRate
  positivity

theorem linear_entry (hr : 1 ≤ R) (hs : 200*(2*(C:ℝ)+10) ≤ α*√(R:ℝ)) :
    8*(R:ℝ)^(C+1)*exp (-(α*R)/200) ≤ exp (-(linearRate α C*R)) := by
  have hn : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hp : (0:ℝ) < R := by linarith
  have hv : 1 ≤ √(R:ℝ) := by simpa using sqrt_le_sqrt hn
  have hl : log R ≤ 2*√(R:ℝ) := by
    have he := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
    rw [log_sqrt hp.le] at he
    linarith
  have hm := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (R:ℝ))
  rw [mul_assoc α,← sq,sq_sqrt hp.le] at hm
  have hj : log 8+((C:ℝ)+1)*log R ≤ (2*(C:ℝ)+9)*√(R:ℝ) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) C)]
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_mul (by norm_num) (by positivity),
    log_pow,log_exp,log_exp,linearRate,div_mul_eq_mul_div,← neg_div,le_div_iff₀ (by positivity)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 200*(2*(C:ℝ)+10)),
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*(C:ℝ)+9)]

theorem Trial.linear_atom (h : Trial ht e p α ε H C u L b) (sc : UniformScale α ε C B u)
    (hw : w ∈ domain (Edge X))
    (hc : Chosen X len (lengthMass ht e p C u w) (mixture ht e p u B w) idx) :
    ∀ a v, actual ht e p C B w idx a v ≤ exp (-(linearRate α C * len idx)) := by
  let F := mixture ht e p u B w
  let μ := lengthMass ht e p C u w
  have s := h.retained hw hc.selected
  have hd := sc.dimensions _ s.live.1
  have hw' (i : Subtype (Retain μ len)) : 0 ≤ normalize (Retain μ len) μ i :=
    div_nonneg (hc.nonneg _) hc.mass_pos.le
  have hh := blend_stochastic hw' (normalize_sum hc.mass_pos) (fun i => hc.law i.val)
  have hm (a v) : F idx a v ≤ exp (-(linearRate α C * len idx)) :=
    (s.trimmed_atom hd.short a v).trans (linear_entry s.pos
      (sc.atom _ (h.plan.wide.linear.2.trans s.scale.1)))
  exact max_step (s.tail_st hd.tail) (conv_max hh hm)

end LinearCycles.Pieces
end
