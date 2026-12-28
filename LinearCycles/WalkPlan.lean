module

public import LinearCycles.TagRotation
public import LinearCycles.WalkMetric

/-! The actual restricted-word model with finite tag alphabet, cutoffs,
metric and score. Parameters are held fixed as the orbit law varies. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry

structure Plan where
  radius : ℕ
  cutoff : ℕ
  horizon : ℕ
  sizes : Finset ℕ
  power : ℕ
  prob : markMass sizes power ≤ 1
  beta : ℝ
  score : ℕ → ℝ

def Plan.tags (p : Plan) := marks p.sizes p.power p.prob

abbrev Letters (X : Digraph V) (p : Plan) := Letter X (Option p.sizes)
def mark {p : Plan} (a : Letters X p) := sizeOfMark a.2

variable (ht : VertexTransitive X) (e : V) (p : Plan) (q : Edge X → ℝ)

def model : Model (Letters X p) V where
  law := draw ht e p.radius q p.tags
  early x := spacing p.sizes (mark (p := p)) x *
    gapTest (metricEdges ht e p.radius p.horizon p.tags q) p.beta p.cutoff
      (first e p.radius) (last ht e p.radius) x
  unit x := by
    have hs := spacing_unit p.sizes (mark (X := X) (p := p)) x
    have hg := gap_unit (metricEdges ht e p.radius p.horizon p.tags q) p.beta p.cutoff
      (first e p.radius) (last ht e p.radius) x
    exact ⟨mul_nonneg hs.1 hg.1,(mul_le_of_le_one_right hs.1 hg.2).trans hs.2⟩
  last := endpoint ht e
  tax := taxSum (mark (p := p))
  score := p.score

theorem early_continuous (x : List (Letters X p)) :
    ContinuousOn (fun q => (model ht e p q).early x) (domain (Edge X)) :=
  continuousOn_const.mul (gap_continuous (metric_continuous ht e p.radius p.horizon p.tags)
    _ _ (first e p.radius) (last ht e p.radius) x)

theorem preserved (g : Aut X) (hg : g • e = e) :
    (model ht e p q).Preserves g.val (rotate g) := by
  refine ⟨draw_inv ht g hg _ _ _,?_,endpoint_turn ht e g hg,tax_turn g sizeOfMark⟩
  intro x
  let K := metricEdges ht e p.radius p.horizon p.tags q
  have hi (u v : V) : best K (g • u) (g • v) = best K u v :=
    metric_inv ht e p.radius p.horizon p.tags q (⟨g.val,g.property⟩ : Automorphism X) u v
  have hd (u v : V) : best (metricEdges ht e p.radius p.horizon p.tags q)
      (g • u) (g • v) = _ := hi u v
  simp only [model,show mark (X := X) (p := p) = label sizeOfMark from rfl,
    spacing_turn,gapTest,turn_length,first,last,initial_turn e _ _ g hg,
    final_turn ht e _ _ g hg,hd]
  rfl

theorem framed : (model ht e p q).Framed X e :=
  ⟨fun x => ⟨frame ht e x,rfl,endpoint_append ht e x⟩,
    fun g hg => ⟨rotate g,preserved ht e p q g hg⟩⟩

theorem final_slot (i : Pair p.radius) :
    (model ht e p q).LastSlot X e (last ht e p.radius i) :=
  ⟨fun x => ⟨frame ht e x,rfl,fun _ hy => final_append ht e p.radius _ x hy⟩,
    fun g hg => ⟨rotate g,preserved ht e p q g hg,fun y _ => final_turn ht e _ _ g hg y⟩⟩

end LinearCycles.Pieces
end
