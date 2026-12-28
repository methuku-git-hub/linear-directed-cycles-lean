module

public import LinearCycles.FrameSnapshot
public import LinearCycles.FrameStep
public import LinearCycles.SmoothTests
public import LinearCycles.CutMass

/-! Identify both stochastic kernels at a lazy step under the weighted
cut law, for arbitrary positions in the observation window. -/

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

abbrev View (X : Digraph V) (p : Plan) (R : ℕ) := Aut X × Word X p R

def baseLaw (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (w : Edge X → ℝ) :=
  translated X ((model ht e p w).terminalLaw R)

def lazyVertex (ht : VertexTransitive X) (e : V) (p : Plan) (R i : ℕ) (z : Word X p R) :=
  mid ht e (i+1) (List.ofFn z)

def seen (ht : VertexTransitive X) (e : V) (p : Plan) (R j i k : ℕ) :=
  observe (fun r => located X (leftVertex ht e p R r))
    (fun r => located X (lazyVertex ht e p R r)) (located X (vertex ht e p R (R-j))) i k

def energy (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (w : Edge X → ℝ) (z : View X p R) := level ht e p R a w z.2

def biased (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (w : Edge X → ℝ) (i : ℕ) :=
  weighted ((model ht e p w).terminalLaw R) (scores (level ht e p R a w) a.incline)
    a.left a.depth i

def beforeStep (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (w : Edge X → ℝ) (j i k : ℕ) :=
  stationary X (biased ht e p R a w i) (leftVertex ht e p R (i+k)) (vertex ht e p R (R-j))

def afterStep (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (w : Edge X → ℝ) (j i k : ℕ) :=
  stationary X (biased ht e p R a w i) (lazyVertex ht e p R (i+k)) (vertex ht e p R (R-j))

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.base_support (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0) :
    Supported ht e p.radius p.tags w (List.ofFn z) :=
  raw_support ((model ht e p w).terminal_raw s.pos s.removed hz).1

theorem Selected.snapshot [Nonempty V] (a : Window) (j : ℕ) (hi : i+k+1 < R) :
    Snapshot (push (weighted (baseLaw ht e p R w) (scores (energy ht e p R a w) a.incline)
      a.left a.depth i) (seen ht e p R j i k)) (lazyStep X w)
      (beforeStep ht e p R a w j i k) (afterStep ht e p R a w j i k) := by
  have he : weighted (baseLaw ht e p R w) (scores (energy ht e p R a w) a.incline)
      a.left a.depth i = translated X (biased ht e p R a w i) :=
    tilt_translate X ((model ht e p w).terminalLaw R) (scores (level ht e p R a w) a.incline)
      a.left a.depth i
  rw [he]
  apply frame_snapshot X (biased ht e p R a w i) (leftVertex ht e p R (i+k))
    (lazyVertex ht e p R (i+k)) (vertex ht e p R (R-j)) (lazyStep X w)
  intro g z hz
  have hh := weighted_support ((model ht e p w).terminalLaw R)
    (scores (level ht e p R a w) a.incline) a.left a.depth i z hz
  exact mid_arc s.valid (s.base_support hh) (i := i+k+1) (by simpa using hi) g

end LinearCycles.Pieces
end
