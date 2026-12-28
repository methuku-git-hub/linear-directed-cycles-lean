module

public import LinearCycles.PastTransfer
public import LinearCycles.PowerSmoothing

/-! The conditional transfer bound for the tilted score on the actual terminal walk. No distribution on artificial pasts is assumed. -/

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

def tiltedWord (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window) (w : Edge X → ℝ)
    (x : List (Letters X p)) :=
  tilt (fun i => deviation ht e p w x (i+1) (a.anchor R)) a.incline

theorem word_right :
    ReadsRight (tiltedWord ht e p R a w) := by
  intro i x y he
  have hh : part x (i+1) (a.anchor R) = part y (i+1) (a.anchor R) := by
    simp only [part,List.drop_take,he]
  simp only [tiltedWord,tilt,deviation,hh]

theorem word_take (hk : a.anchor R ≤ k) :
    tiltedWord ht e p R a w (x.take k) = tiltedWord ht e p R a w x := by
  funext i
  simp only [tiltedWord,tilt,deviation,part,List.take_take,min_eq_left hk]

def cutTransfer (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (a : Window)
    (w : Edge X → ℝ) (h N : ℕ) (c : ℝ) (k i : ℕ) (z : Word X p R) :=
  W (scores (level ht e p R a w) a.incline) a.left a.depth i z *
    (model ht e p w).prediction (i+1)
      (missing (tiltedWord ht e p R a w) h N c i) (part (List.ofFn z) (i+1) k)

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.reference_cost (h₁ : 1 < k) (hk : k ≤ R) :
    let D := model ht e p w
    D.referenceMass R k ≤ 8*(R:ℝ)^C*D.removed R := by
  let D := model ht e p w
  exact (D.reference_bound s.plan.bounds.small s.advance.1 s.advance.2.2 h₁ hk).trans
    (by linarith [s.terminal_cost])

theorem Selected.transfer (ha : a.fits R) (hk : a.anchor R ≤ k) (hl : k ≤ R)
    (hh : 0 < h) (hn : 0 < N) (c : ℝ) :
    ∑ i ∈ Finset.range (a.left+1), ((model ht e p w).terminalLaw R).mean
      (cutTransfer ht e p R a w h N c k i) ≤
        priceOfPrior a.left h N c a.depth (8*(R:ℝ)^C) := by
  have hr := s.pos
  have hu : a.left+1 < k := by
    unfold Window.fits at ha
    unfold Window.anchor at hk
    omega
  have he := past_transfer (model ht e p w) a.pos hh hn (word_right (ht := ht) (e := e)
    (p := p) (R := R) (a := a) (w := w)) hu hl s.removed (by positivity : 0 < 8*(R:ℝ)^C)
      (s.reference_cost (by omega) hl) c
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => Law.congr _ fun z _ => ?_)) he
  unfold predicted cutTransfer W
  rw [word_take hk]
  rfl

end LinearCycles.Pieces
end
