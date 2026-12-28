module

public import LinearCycles.SlotVisit
public import LinearCycles.ContinuousStop

/-! Every pair of recorded slots separated by a long interval satisfies the geometric restriction, even when the interval is the entire terminal word. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Intervals.Model
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n : ℕ} {x y : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b C H L R : ℕ}

def walkMetric (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ) :=
  metricEdges ht e p.radius p.horizon p.tags w

def SeparatedVisits (K : Kernel V) (β : ℝ) (G n M : ℕ) (Y : ℕ → Fin M → V) : Prop :=
  ∀ i j, i ≤ j → j < n → G ≤ j+1-i → ∀ a b,
    best K (Y i a) (Y j b) < exp (-(β*((j+1-i:ℕ):ℝ)))

def recording (ht : VertexTransitive X) (e : V) (p : Plan) (g : Aut X)
    (x : List (Letters X p)) (i : ℕ) (a : Fin (p.radius+3)) :=
  g • slotVisit ht e p i a.val x

theorem recorded_gap (hx : (model ht e p w).pre (model ht e p w).test x ≠ 0)
    (hb : 0 < p.beta) (hc : 0 < p.cutoff) (g : Aut X) :
    SeparatedVisits (walkMetric ht e p w) p.beta p.cutoff x.length (p.radius+3)
      (recording ht e p g x) := by
  intro i j hi hj hg a b
  have hu := active_early _ hx (show i < j+1 by omega) hj
  have hp : gapTest (walkMetric ht e p w) p.beta p.cutoff (first e p.radius)
      (last ht e p.radius) (part x i (j+1)) ≠ 0 := right_ne_zero_of_mul hu
  have hl := part_length x i (show j+1 ≤ x.length from hj)
  have hh := gap_positive hb hc hp (hg.trans hl.ge) (a,b)
  rw [hl] at hh
  have he (f : Aut X) (v z : V) :
      best (walkMetric ht e p w) (f • v) (f • z) = best (walkMetric ht e p w) v z :=
    metric_inv ht e p.radius p.horizon p.tags w (⟨f.val,f.property⟩ : Automorphism X) v z
  unfold recording
  rw [he,visit_first _ _ hi hj,visit_last _ _ hi hj,he]
  exact hh

theorem Selected.terminal_geometry (s : Selected ht e p α ε H C u L b w R)
    {z : Fin R → Letters X p} (hz : ((model ht e p w).terminalLaw R).mass z ≠ 0) (g : Aut X) :
    SeparatedVisits (walkMetric ht e p w) p.beta p.cutoff R (p.radius+3)
      (recording ht e p g (List.ofFn z)) := by
  have hp := s.plan.bounds
  have hx := ((model ht e p w).terminal_raw s.pos s.removed hz).2
  simpa only [List.length_ofFn] using recorded_gap hx hp.beta
    (lt_of_lt_of_le (by decide : 0 < 6) hp.geo) g

end LinearCycles.Pieces
end
