module

public import LinearCycles.ScoreChange

/-! Control every successive starting cut by comparing the observed
anchored interval with the interval after its first piece is dropped. -/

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
variable {J : ℝ}

def spike (D : Model (Letters X p) V) (a : Window) (R : ℕ) (J : ℝ) (i : ℕ)
    (z : Word X p R) :=
  let m := a.anchor R - (i+1)
  D.surge 1 m J (D.saved m) (part (List.ofFn z) (i+1) (a.anchor R))

theorem remove_prefix {A : Type} (x : List A) (hi : i+1 ≤ j) :
    part (part x i j) 1 (j-i) = part x (i+1) j := by
  rw [part_part _ (by omega) le_rfl,Nat.add_sub_of_le (by omega)]

variable (s : Selected ht e p α ε H C u L b w R) (h : a.fits R)
include s h

theorem Selected.anchor_step (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0)
    (hi : i < a.left) (hJ : 0 < J)
    (hh : ¬ spike (p := p) (model ht e p w) a R J i z) :
    level ht e p R a w z (i+1) - level ht e p R a w z i ≤ log J + 2 := by
  let D := model ht e p w
  let j := a.anchor R
  let k := i+1
  let x := List.ofFn z
  let y := part x k j
  let y' := part x (k+1) j
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Window.bounds h hi.le
  obtain ⟨h₅,_,h₆,_⟩ := Window.bounds h (i := i+1) hi
  have he : j-k-1 = j-(k+1) := by omega
  have hm : part y 1 (j-k) = y' := remove_prefix x h₅
  have hu : D.saved (j-k) (D.last y) ≤ J*D.saved (j-k-1) (D.last (part y 1 (j-k))) :=
    le_of_not_gt hh
  rw [he,hm] at hu
  have hc := info_change (s.segment hz h₁ h₂ h₃) (s.segment hz h₅ h₂ h₆) hJ hu
  have hl : y.length = j-k := part_length _ _ (by simpa [x,j] using h₂)
  have ht : D.tax y' ≤ D.tax y := by
    rw [← hm]
    exact smaller_tax (mark (p := p)) y (by unfold j k; omega) hl.ge
  have hd := score_diff s.plan.wide.upper (show j-(k+1) ≤ j-k by omega)
  rw [show j-k-(j-(k+1)) = 1 by unfold j k; omega,Nat.cast_one] at hd
  change (-log (D.saved (j-(k+1)) (D.last y')) + D.tax y' - p.score (j-(k+1))) -
    (-log (D.saved (j-k) (D.last y)) + D.tax y - p.score (j-k)) ≤ _
  rw [s.plan.score_eq]
  change -log (D.saved (j-(k+1)) (D.last y')) ≤ -log (D.saved (j-k) (D.last y)) + log J at hc
  linarith

end LinearCycles.Pieces
end
