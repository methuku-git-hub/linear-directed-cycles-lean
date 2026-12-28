module

public import LinearCycles.WalkPlan
public import LinearCycles.MetricLocality
public import LinearCycles.RetainedRow

/-! The subword from boundary i to boundary j, observed in the frame
at i. In particular its endpoint law has the correct coordinates for a cut. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

variable {ht : VertexTransitive X} {P : Law T} {a : Letter X T}
variable {x : List (Letter X T)} {i j n : ℕ}
open Geometry

def position (ht : VertexTransitive X) (e : V) (i : ℕ) (x : List (Letter X T)) :=
  endpoint ht e (x.take i)

omit [Fintype V] [Fintype T] in
theorem cut_prefix (x : List (Letter X T)) (hi : i ≤ j) :
    x.take i ++ part x i j = x.take j := by
  simpa only [part,List.take_take,min_eq_left hi] using List.take_append_drop i (x.take j)

omit [Fintype V] [Fintype T] in
theorem position_eq (ht : VertexTransitive X) (e : V) (x : List (Letter X T)) (hi : i ≤ j) :
    position ht e j x = frame ht e (x.take i) • endpoint ht e (part x i j) := by
  rw [position,← cut_prefix x hi,endpoint_append]

omit [Fintype V] [Fintype T] in
theorem position_full (ht : VertexTransitive X) (e : V) (x : List (Letter X T)) :
    position ht e x.length x = endpoint ht e x := by rw [position,List.take_length]

theorem position_range (hq : q ∈ domain (Edge X)) (hx : Supported ht e r P q x)
    (hi : i ≤ j) (hj : j ≤ x.length) (g : Aut X) :
    ReachWithin X ((j-i)*(r+1)) (g • position ht e i x) (g • position ht e j x) := by
  have hu : Supported ht e r P q (part x i j) :=
    fun a ha => hx a (List.mem_of_mem_take (List.mem_of_mem_drop ha))
  have hh := endpoint_range hq hu
  rw [part_length _ _ hj] at hh
  rw [position_eq ht e x hi]
  exact (reachWithin_invariant X (automorphismGroup_invariant X) g _ _ _).mpr
    ((reachWithin_invariant X (automorphismGroup_invariant X) (frame ht e (x.take i)) _ _ _).mpr hh)

variable {p : Plan}

theorem segment_transition (ht : VertexTransitive X) (e : V) (p : Plan) (q : Edge X → ℝ)
    (x : List (Letters X p)) (hi : i ≤ j) (g : Aut X) :
    let D := model ht e p q
    D.transition ht e (j-i) (g • position ht e i x) (g • position ht e j x) =
      D.saved (j-i) (D.last (part x i j)) := by
  rw [position_eq ht e x hi]
  have hh := (model ht e p q).saved_at (n := j-i) ht (framed ht e p q)
    (g*frame ht e (x.take i)) (endpoint ht e (part x i j))
  simp only [mul_smul] at hh
  exact hh

end LinearCycles.Pieces
end
