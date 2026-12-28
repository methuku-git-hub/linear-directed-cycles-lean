module

public import LinearCycles.InternalTags
public import LinearCycles.WalkPlan

/-! All restrictions on a constituent word ignore its final tag. Its motion and both terminal slots are also unchanged. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

variable (ht : VertexTransitive X) (e : V) (r i : ℕ)

omit [Fintype V] [Fintype T] in
theorem free_initial : FreeTag (initial (T := T) e r i (X := X)) := by
  intro x a t u
  cases x with
  | nil => cases i <;> rfl
  | cons => rfl

omit [Fintype V] [Fintype T] in
theorem free_final : FreeTag (finalAt (T := T) ht e r i) := by
  intro x a t u
  rw [final_append _ _ _ _ _ (by simp),final_append _ _ _ _ _ (by simp)]
  cases i <;> rfl

omit [Fintype V] [Fintype T] in
theorem free_frame : FreeTag (frame (T := T) ht e) := by
  intro x a t u
  rw [frame_append,frame_append]
  rfl

omit [Fintype V] [Fintype T] in
theorem free_endpoint : FreeTag (endpoint (T := T) ht e) := by
  intro x a t u
  rw [endpoint,endpoint,free_frame ht e x a t u]

variable (p : Plan) (w : Edge X → ℝ)

theorem free_early : FreeTag (model ht e p w).early := by
  intro x a t u
  let M := metricEdges ht e p.radius p.horizon p.tags w
  let tag := mark (X := X) (p := p)
  let G : List (Letters X p) → ℝ := gapTest M p.beta p.cutoff (first e p.radius) (last ht e p.radius)
  change spacing p.sizes tag (x++[(a,t)]) * G (x++[(a,t)]) =
    spacing p.sizes tag (x++[(a,u)]) * G (x++[(a,u)])
  rw [free_spacing _ _ x a t u]
  simp only [G,gapTest,List.length_append,List.length_cons,List.length_nil,first,last,
    free_initial e _ _ x a t u,free_final ht e _ _ x a t u]

theorem free_restriction : FreeTag (model ht e p w).test := by
  intro x a t u
  let D := model ht e p w
  have he : D.tax (x++[(a,t)]) = D.tax (x++[(a,u)]) :=
    free_tax (mark (p := p) (X := X)) _ _ _ _
  have hf : D.last (x++[(a,t)]) = D.last (x++[(a,u)]) := free_endpoint ht e _ _ _ _
  change D.test (x++[(a,t)]) = D.test (x++[(a,u)])
  have hg : D.early (x++[(a,t)]) = D.early (x++[(a,u)]) := free_early ht e p w x a t u
  rw [D.test_eq,D.test_eq (x++[(a,u)]),hg,he,hf]
  simp

theorem free_weight : FreeTag (weight (model ht e p w).test) :=
  (free_restriction ht e p w).weight

end LinearCycles.Pieces
end
