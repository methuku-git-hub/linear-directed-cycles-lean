module

public import LinearCycles.WalkPosition
public import LinearCycles.ContinuousStop

/-! On a positive terminal trajectory use the normalized retained law of
each shorter observed segment. Prove continuity and a uniform lower bound. -/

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

def deviation (ht : VertexTransitive X) (e : V) (p : Plan) (q : Edge X → ℝ)
    (x : List (Letters X p)) (i j : ℕ) :=
  let D := model ht e p q
  let y := part x i j
  (-log (D.saved (j-i) (D.last y))) + D.tax y - D.score (j-i)

theorem entry_cont (hw : w ∈ domain (Edge X)) (hc : Earlier ht e p w n)
    (hi : i < n) (v : V) :
    ContinuousWithinAt (fun q => (model ht e p q).entry i v) (domain (Edge X)) w := by
  unfold entry
  apply avg_cont hw ht e p
  intro y hy
  change ContinuousWithinAt (fun q => if endpoint ht e y = v then
    weight (model ht e p q).test y else 0) _ _
  by_cases hv : endpoint ht e y = v
  · simp only [ite_eq_left hv]
    exact weight_cont hc (hy.trans_lt hi)
  simp only [ite_eq_right hv]
  exact continuousWithinAt_const

variable (s : Selected ht e p α ε H C u L b w R)
include s

theorem Selected.saved_cont (hi : i < R) (v : V) :
    ContinuousWithinAt (fun q => (model ht e p q).saved i v) (domain (Edge X)) w :=
  (entry_cont s.valid s.earlier hi v).div (sigma_cont s.valid s.earlier hi)
    (s.advance.1 i hi).1.ne'

variable (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0)
    (hi : i ≤ j) (hj : j ≤ R) (hk : j-i < R)
include hz hi hj hk

theorem Selected.segment :
    let D := model ht e p w
    let y := part (List.ofFn z) i j
    0 < D.saved (j-i) (D.last y) :=
  div_pos ((model ht e p w).terminal_part s.pos s.removed hz hi hj hk).2
    (s.advance.1 _ hk).1

theorem Selected.continuous_score :
    ContinuousWithinAt (fun q => deviation ht e p q (List.ofFn z) i j) (domain (Edge X)) w := by
  have hh := s.saved_cont hk (endpoint ht e (part (List.ofFn z) i j))
  exact (((hh.log (s.segment hz hi hj hk).ne').neg).add
    (continuousWithinAt_const (b := taxSum (mark (p := p)) (part (List.ofFn z) i j)))).sub
    (continuousWithinAt_const (b := p.score (j-i)))

theorem Selected.score_floor (hl : 2 ≤ j-i) :
    -log 2 ≤ deviation ht e p w (List.ofFn z) i j := by
  let D := model ht e p w
  let y := part (List.ofFn z) i j
  have he : y.length = j-i := part_length _ _ (by simpa using hj)
  obtain ⟨hh,hv⟩ := D.terminal_part s.pos s.removed hz hi hj hk
  have ht' := D.score_floor s.advance.1 s.plan.bounds.small (y := y)
    (hl.trans_eq he.symm) (he.trans_lt hk) hh (by rw [he]; exact hv)
  rw [he] at ht'
  exact ht'

end LinearCycles.Pieces
end
