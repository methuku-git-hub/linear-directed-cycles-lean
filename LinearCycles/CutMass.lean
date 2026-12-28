module

public import LinearCycles.TypicalCuts

/-! Lower bound for the actual cut normalization and upper bound on
the expected variation of successive weights. -/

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

def normalizer (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window) (w : Edge X → ℝ) :=
  Z ((model ht e p w).terminalLaw R) (scores (level ht e p R a w) a.incline) a.left a.depth

theorem jump_pos (a : Window) (C : ℕ) (hr : 0 < R) : 0 < jump a (ratioLimit R C) := by
  have he : (1:ℝ) ≤ R := by exact_mod_cast hr
  have hv : 1 ≤ ratioLimit R C := one_le_pow₀ he
  unfold jump
  linarith [a.up,log_nonneg hv]

variable (s : Selected ht e p α ε H C u L b w R) (h : a.fits R)
include s h

theorem Selected.bad_cost :
    let J := ratioLimit R C
    let Y := scores (level ht e p R a w) a.incline
    let P := (model ht e p w).terminalLaw R
    (a.left:ℝ)*P.prob (fun z => ¬good Y a.left (jump a J) (net a J) z) ≤ 1 ∧
      1/2 ≤ P.prob (good Y a.left (jump a J) (net a J)) := by
  let J := ratioLimit R C
  let Y := scores (level ht e p R a w) a.incline
  let P := (model ht e p w).terminalLaw R
  have he := s.exception h
  have hr := s.scale.2
  have hl : (a.left:ℝ) ≤ R := by
    unfold Window.fits at h
    exact_mod_cast (show a.left ≤ R by omega)
  have hp : (2:ℝ) ≤ R := by exact_mod_cast (show 2 ≤ R by omega)
  have hu := le_self_pow₀ (by linarith : (1:ℝ) ≤ R) (by decide : (10:ℕ) ≠ 0)
  have hn : 0 < (R:ℝ) := by linarith
  constructor
  · exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
      (by rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]; exact hl.trans hu)
  dsimp only at he
  rw [Law.prob_compl] at he
  have ht : 1/(R:ℝ)^10 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (hp.trans hu)
  linarith

theorem Selected.normalizer_lb :
    let J := ratioLimit R C
    net a J ≤ 2 * jump a J * normalizer ht e p R a w := by
  let J := ratioLimit R C
  let Y := scores (level ht e p R a w) a.incline
  let P := (model ht e p w).terminalLaw R
  have hj := jump_pos a C s.pos
  have hh := Z_lb P Y hj.le a.left a.depth (net a J)
  change net a J ≤ 2 * jump a J * Z P Y a.left a.depth
  by_cases hn : 0 ≤ net a J
  · have he := mul_le_mul_of_nonneg_left (s.bad_cost h).2 hn
    linarith
  exact (le_of_not_ge hn).trans (mul_nonneg (mul_nonneg (by norm_num) hj.le) (Z_pos _ _ _ _).le)

theorem Selected.variation_bound :
    let J := ratioLimit R C
    let Y := scores (level ht e p R a w) a.incline
    let P := (model ht e p w).terminalLaw R
    a.depth * P.mean (expense Y a.left a.depth) ≤
      2*a.depth + 2*jump a J*normalizer ht e p R a w := by
  let Y := scores (level ht e p R a w) a.incline
  let P := (model ht e p w).terminalLaw R
  have hh := expense_mean P Y a.pos (jump_pos a C s.pos).le a.left (net a (ratioLimit R C))
  have he := mul_le_mul_of_nonneg_left (s.bad_cost h).1 a.pos.le
  exact hh.trans (by unfold normalizer; linarith)

end LinearCycles.Pieces
end
