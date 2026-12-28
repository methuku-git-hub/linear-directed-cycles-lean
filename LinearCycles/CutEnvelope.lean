module

public import LinearCycles.WordEnvelope
public import LinearCycles.SpliceRisk

/-! Uniformly in the final cut, the unconditioned word left after trimming is dominated by a sum of shorter retained laws. -/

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
open Info
variable {k m t : ℕ}
variable {B : ℕ} {K : Kernel V} {γ ξ : ℝ}
variable {Y : List (Letters X p) → ℕ → ℝ} {h N : ℕ}

abbrev CutWord (X : Digraph V) (p : Plan) (R : ℕ) (a : Window) :=
  Fin (a.left+1) × Word X p R

def cutLaw (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (w : Edge X → ℝ) : Law (CutWord X p R a) :=
  joint ((model ht e p w).terminalLaw R) (scores (level ht e p R a w) a.incline) a.left a.depth

def cutWord (j : Fin (a.right+1)) (z : CutWord X p R a) :=
  part (List.ofFn z.2) (z.1.val+1) (R-j.val)

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.part_mean (hi : 0 < i) (hj : i < j) (hj' : j ≤ R) (F : List (Letters X p) → ℝ)
    (hf : ∀ x, 0 ≤ F x) :
    let D := model ht e p w
    (D.terminalLaw R).mean (fun z => F (part (List.ofFn z) i j)) ≤
      8*(R:ℝ)^C*D.keptAvg (j-i) F := by
  let D := model ht e p w
  have hp : 0 < D.sigma (j-i) := (s.advance.1 _ (by omega)).1
  exact s.block_cost hi hj hj' (D.kept_nn _ hf) hf
    (le_of_eq (mul_div_cancel₀ _ hp.ne').symm)

theorem Selected.cut_envelope (hs : a.short R) (j : Fin (a.right+1)) :
    (model ht e p w).Envelope (cutLaw ht e p R a w) (cutWord j)
      (Finset.range R) (fun _ => 8*(R:ℝ)^(C+1)) := by
  let D := model ht e p w
  let P := D.terminalLaw R
  let Y := scores (level ht e p R a w) a.incline
  intro F hF
  let B := ∑ m ∈ Finset.range R, D.keptAvg m F
  have hn : 0 ≤ B := sum_nonneg fun _ _ => D.kept_nn _ hF
  rw [Law.mean,Fintype.sum_prod_type,← Finset.mul_sum]
  refine le_trans (b := ∑ _ : Fin (a.left+1), 8*(R:ℝ)^C*B) (sum_le_sum fun r _ => ?_) ?_
  · have hl := (s.long_cut hs j (Nat.le_of_lt_succ r.isLt)).1
    have hh := s.part_mean (Nat.succ_pos r.val) hl (Nat.sub_le _ _) F hF
    refine le_trans (le_trans ?_ hh) (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun m => D.keptAvg m F) (fun _ _ => D.kept_nn _ hF)
        (mem_range.mpr (by omega))) (by positivity))
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (joint_le P Y a.pos (r,z)) (hF _)
  have hl : ((a.left+1:ℕ):ℝ) ≤ R := by
    unfold Window.short at hs
    exact_mod_cast (by omega : a.left+1 ≤ R)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 8*(R:ℝ)^C*B)).trans_eq ?_
  change (R:ℝ)*(8*(R:ℝ)^C*B) = 8*(R:ℝ)^(C+1)*B
  ring

end LinearCycles.Pieces
end
