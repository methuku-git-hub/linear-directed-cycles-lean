module

public import LinearCycles.SegmentScore
public import LinearCycles.CutKernel
public import LinearCycles.CutEntropy
public import LinearCycles.SelectedScale

/-! The first cut is scored relative to a fixed anchor, and the other
cut is uniform. Both sets of choices are indexed from zero. -/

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
abbrev Word (X : Digraph V) (p : Plan) (R : ℕ) := Fin R → Letters X p

structure Window where
  left : ℕ
  right : ℕ
  incline : ℝ
  depth : ℝ
  up : 0 ≤ incline
  pos : 0 < depth

def Window.fits (a : Window) (R : ℕ) := a.left + a.right + 4 ≤ R

def Window.anchor (a : Window) (R : ℕ) := R - (a.right+1)

def vertex (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (i : ℕ) (z : Word X p R) :=
  position ht e i (List.ofFn z)

def level (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window) (q : Edge X → ℝ)
    (z : Word X p R) (i : ℕ) :=
  deviation ht e p q (List.ofFn z) (i+1) (a.anchor R)

def leftVertex (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (i : ℕ) :=
  vertex ht e p R (i+1)

def cutAt (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (q : Edge X → ℝ) (j : Fin (a.right+1)) : Kernel V :=
  cutKernel ((model ht e p q).terminalLaw R) (scores (level ht e p R a q) a.incline)
    (leftVertex ht e p R) (vertex ht e p R (R-j.val)) a.left a.depth X

def trimmed (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (q : Edge X → ℝ) : Kernel V :=
  blend (Tests.flat (Fin (a.right+1))).mass (cutAt ht e p R a q)

variable (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window) (q : Edge X → ℝ)

theorem cut_stochastic (j : Fin (a.right+1)) : Stochastic X (cutAt ht e p R a q j) :=
  cut_st _ _ _ _ _ _ ht

theorem trimmed_stochastic : Stochastic X (trimmed ht e p R a q) :=
  blend_stochastic (Tests.flat _).nonneg (Tests.flat _).norm (cut_stochastic ht e p R a q)

theorem cut_observation (j : Fin (a.right+1)) [Nonempty V] :
    AtCut (translated X ((model ht e p q).terminalLaw R))
      (scores (fun z => level ht e p R a q z.2) a.incline)
      (fun i => located X (leftVertex ht e p R i)) (located X (vertex ht e p R (R-j.val)))
      a.left a.depth (cutAt ht e p R a q j) :=
  cut_identity ((model ht e p q).terminalLaw R) (scores (level ht e p R a q) a.incline)
    (leftVertex ht e p R) (vertex ht e p R (R-j.val)) a.left a.depth X

end LinearCycles.Pieces
end
