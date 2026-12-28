module

public import LinearCycles.RotatedScore

/-! Uniform comparison on a change of coordinates at the join. The T+1 residue classes keep the changed letter out of subsequent tests. -/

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
variable {g : Aut X}
def rotatedRisk (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (w : Edge X → ℝ) (h N : ℕ) (c : ℝ) (k : ℕ) (g : Aut X) (i : ℕ) (z : Word X p R) :=
  (model ht e p w).prediction (i+1)
      (missing (tiltedWord ht e p R a w) h N c i) (turn (rotate g) (part (List.ofFn z) (i+1) k))

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.rotate_transfer (ha : a.fits R) (hk : a.anchor R ≤ k) (hl : k ≤ R)
    (hh : 0 < h) (hn : 0 < N) (c : ℝ) (hg : g • e = e) :
    let Y := scores (level ht e p R a w) a.incline
    let D := model ht e p w
    normalizer ht e p R a w * (joint (D.terminalLaw R) Y a.left a.depth).mean (fun z =>
      rotatedRisk ht e p R a w h N c k g z.1.val z.2) ≤
        priceOfPrior a.left h N c a.depth (8*(R:ℝ)^C) + 4*log (8*(R:ℝ)^C) := by
  let D := model ht e p w
  let P := D.terminalLaw R
  let Y := tiltedWord ht e p R a w
  let Q := scores (level ht e p R a w) a.incline
  let F := missing Y h N c
  let S := Finset.range (a.left+1)
  have hR := s.pos
  have hu : a.left+1 < k := by
    unfold Window.fits at ha
    unfold Window.anchor at hk
    omega
  have hp := D.reference_pos s.removed (by omega : 0 < k) hl
  have hs (i) (hi : i ∈ S) : i+1 < k := by have := mem_range.mp hi; omega
  have hx := D.rotated_comparison hp hl hs
    ((show ReadsRight Y from word_right).adapted a.left h N c a.pos) (Subset.refl _)
    (preserved ht e p w g hg)
    (fun i hi _ _ he => future_weight hg (Nat.le_of_lt_succ (mem_range.mp hi)) he)
  have hv := hx.transfer (Nat.succ_pos N) (by positivity : 0 < 8*(R:ℝ)^C)
    (D.reference_dominates s.removed (by omega) hl hp (s.reference_cost (by omega) hl))
  dsimp only
  unfold normalizer
  rw [joint_mean P Q _ _ (rotatedRisk ht e p R a w h N c k g)]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => Law.congr _ fun z _ => ?_)) (hv.trans ?_)
  · unfold rotated W
    unfold Y
    rw [word_take hk]
    rfl
  have hc := record_sum P Y k a.left c hh hn a.pos
  unfold S
  unfold P at hc
  rw [priceOfPrior,Nat.cast_add,Nat.cast_one]
  linarith only [hc]

end LinearCycles.Pieces
end
