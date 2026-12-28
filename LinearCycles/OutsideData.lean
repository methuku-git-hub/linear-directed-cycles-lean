module

public import LinearCycles.SuffixFrame
public import LinearCycles.HiddenPrice

/-! The exterior records the two exposed stretches, the initial vertex of the right one, the missing word's last tag and its internal tag sum. The left word already contains the other boundary tag. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n a b : ℕ} {x y z : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b₀ C H L R : ℕ}

structure Outside (X : Digraph V) (p : Plan) where
  left : List (Letters X p)
  base : V
  right : List (Letters X p)
  seam : Option p.sizes
  cost : ℕ

variable (ht : VertexTransitive X) (e : V)
variable {E : Outside X p}

def outsideData (x y z : List (Letters X p)) : Outside X p :=
  ⟨x,endpoint ht e (x++y),readFrom ht e (frame ht e (x++y)) z,lastMark y,insideCost y⟩

def exterior (i j : ℕ) (l : List (Letters X p)) : Outside X p :=
  outsideData ht e (l.take i) (part l i (l.length-j)) (l.drop (l.length-j))

def Outside.target (E : Outside X p) := shift ht e E.base • endpoint ht e E.right

def Outside.price (w : Edge X → ℝ) (k : ℕ) (E : Outside X p) :=
  let D := model ht e p w
  D.wordProb E.left * D.wordProb E.right * p.tags.mass E.seam * exp ((E.cost:ℝ)-p.score k)

omit [Fintype V] in
theorem outside_append (hx : x.length = i) (hz : z.length = j) (y : List (Letters X p)) :
    exterior ht e i j (x++y++z) = outsideData ht e x y z := by
  subst i j
  have h : (x++y++z).length - z.length = (x++y).length := by rw [List.length_append,Nat.add_sub_cancel]
  rw [exterior,h,part,List.take_left,List.drop_left,List.drop_left,
    List.take_append_of_le_length (by simp),List.take_left]

omit [Fintype V] in
theorem outside_decomp (hl : i+j ≤ x.length) :
    x.take i ++ part x i (x.length-j) ++ x.drop (x.length-j) = x := by
  rw [cut_prefix x (by omega : i ≤ x.length-j),List.take_append_drop]

omit [Fintype V] in
theorem outside_lengths (hl : i+j ≤ x.length) :
    (exterior ht e i j x).left.length = i ∧ (exterior ht e i j x).right.length = j := by
  simp only [exterior,outsideData,aligned_length,List.length_take,List.length_drop]
  omega

omit [Fintype V] in
theorem outside_target (hl : i+j ≤ x.length) :
    (exterior ht e i j x).target ht e = endpoint ht e x := by
  have hh (x y z : List (Letters X p)) :
      (outsideData ht e x y z).target ht e = endpoint ht e (x++y++z) := by
    rw [endpoint_append]
    exact aligned_end ht e (frame ht e (x++y)) z
  rw [exterior,hh,outside_decomp hl]

omit [Fintype V] in
theorem outside_eq (x y z : List (Letters X p)) :
    outsideData ht e x y z = E ↔
      x = E.left ∧ lastMark y = E.seam ∧
      (frame ht e x • endpoint ht e y = E.base ∧ insideCost y = E.cost) ∧
      readFrom ht e (frame ht e (x++y)) z = E.right := by
  cases E
  simp only [outsideData,Outside.mk.injEq,endpoint_append]
  tauto

end LinearCycles.Pieces
end
