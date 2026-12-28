module

public import LinearCycles.TrimmedAtom

/-! The exponential endpoint estimate absorbs both the stopping and the
cut losses uniformly once the ball parameter is sufficiently large. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
variable {γ : ℝ}

theorem price_exponential (hr : 1 ≤ R) (hg : γ ≤ 1/2)
    (hs : 200*(2*(C:ℝ)+10) ≤ α*√(R:ℝ)) :
    8*(R:ℝ)^(C+1)*exp (-(α*R)/200) ≤ (target γ R)⁻¹ := by
  have hn : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hp : (0:ℝ) < R := by linarith
  have hv : 1 ≤ √(R:ℝ) := by simpa using sqrt_le_sqrt hn
  have hl : log R ≤ 2*√(R:ℝ) := by
    have he := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
    rw [log_sqrt hp.le] at he
    linarith
  have hm := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (R:ℝ))
  rw [mul_assoc α,← sq,sq_sqrt hp.le] at hm
  have hw : (R:ℝ)^γ ≤ √(R:ℝ) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hn hg
  rw [target,← exp_neg,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_mul (by norm_num) (by positivity),
    log_pow,log_exp,log_exp]
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) C)]

theorem absorb_cost (ha : 0 < α) (C : ℕ) :
    ∃ U : ℕ, ∀ u ≥ U, ∀ R : ℕ, u ≤ 4*R → 200*(2*(C:ℝ)+10) ≤ α*√(R:ℝ) := by
  let t := 200*(2*(C:ℝ)+10)/α
  obtain ⟨U,hU⟩ := exists_nat_gt (4*t^2)
  refine ⟨U,fun u hu R hr => ?_⟩
  have hh : (U:ℝ) ≤ 4*R := by exact_mod_cast hu.trans hr
  have he : t^2 ≤ R := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have hv := sqrt_le_sqrt he
  rw [sqrt_sq ht] at hv
  rw [mul_comm α]
  exact (div_le_iff₀ ha).mp hv

theorem entries (ha : 0 < α) (C : ℕ) (hg : γ ≤ 1/2) :
    ∃ U, ∀ u ≥ U, ∀ {V : Type} [Fintype V] {X : Digraph V} {ht : VertexTransitive X}
      {e : V} {p : Plan} {ε : ℝ} {H L b R : ℕ} {q : Edge X → ℝ} {a : Window},
      Selected ht e p α ε H C u L b q R → a.short R →
      ∀ v y, trimmed ht e p R a q v y ≤ (target γ R)⁻¹ := by
  obtain ⟨U,hU⟩ := absorb_cost ha C
  refine ⟨U,?_⟩
  intro u hu V _ X ht e p ε H L b R q a s h v y
  exact (s.trimmed_atom h v y).trans (price_exponential s.pos hg
    (hU u hu R (s.plan.wide.linear.2.trans s.scale.1)))

end LinearCycles.Pieces
end
