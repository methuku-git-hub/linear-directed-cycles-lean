module

public import LinearCycles.ExtensionTags

/-! Describe the coordinates of a more informative exterior. The suffix is read from its new starting vertex. Its old part is uniquely determined by transport. -/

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
variable {E : Outside X p}
variable {E' E'' : Outside X p}

structure LeftGrowth (E E' : Outside X p) (y : List (Letters X p)) : Prop where
  left : E'.left = E.left ++ y
  right : E'.right = E.right
  base : E'.base = E.base
  seam : E'.seam = E.seam
  cost : E.cost = insideCost y + sizeOfMark (lastMark y) + E'.cost

structure RightGrowth (ht : VertexTransitive X) (e : V) (E E' : Outside X p)
    (y : List (Letters X p)) : Prop where
  left : E'.left = E.left
  right : ∃ z, E'.right = y ++ z ∧
    readFrom ht e (shift ht e E'.base * frame ht e y) z = E.right
  base : shift ht e E'.base • endpoint ht e y = E.base
  seam : lastMark y = E.seam
  cost : E.cost = E'.cost + sizeOfMark E'.seam + insideCost y

omit [Fintype V] in
theorem read_injective (ht : VertexTransitive X) (e : V) (g : Aut X) :
    Function.Injective (readFrom ht e g (p := p)) := by
  intro x y
  cases x <;> cases y <;> simp [readFrom,turn]

omit [Fintype V] in
theorem outside_ext (hl : E.left = E'.left) (hr : E.right = E'.right)
    (hb : E.base = E'.base) (hs : E.seam = E'.seam) (hc : E.cost = E'.cost) : E = E' := by
  cases E; cases E'
  exact Outside.mk.injEq _ _ _ _ _ _ _ _ _ _ |>.mpr ⟨hl,hb,hr,hs,hc⟩

omit [Fintype V] in
theorem LeftGrowth.unique (a : LeftGrowth E E' y) (b : LeftGrowth E E'' y) : E' = E'' :=
  outside_ext (a.left.trans b.left.symm) (a.right.trans b.right.symm)
    (a.base.trans b.base.symm) (a.seam.trans b.seam.symm) (Nat.add_left_cancel (a.cost.symm.trans b.cost))

omit [Fintype V] in
theorem RightGrowth.unique (a : RightGrowth ht e E E' y) (b : RightGrowth ht e E E'' y)
    (hb : E'.base = E''.base) (hs : E'.seam = E''.seam) : E' = E'' := by
  refine outside_ext (a.left.trans b.left.symm) ?_ hb hs ?_
  · obtain ⟨z,hz,he⟩ := a.right
    obtain ⟨z',hz',he'⟩ := b.right
    rw [hb] at he
    rw [hz,hz',read_injective _ _ _ (he.trans he'.symm)]
  have he := a.cost.symm.trans b.cost
  rw [hs] at he
  exact Nat.add_right_cancel (Nat.add_right_cancel he)

omit [Fintype V] in
theorem left_growth (ht : VertexTransitive X) (e : V) (x z : List (Letters X p))
    (hy : 0 < y.length) {l : List (Letters X p)} (hl : 0 < l.length) :
    LeftGrowth (outsideData ht e x (y++l) z) (outsideData ht e (x++y) l z) y := by
  constructor <;> simp only [outsideData,List.append_assoc,lastMark_append y hl,inside_split hy hl]

omit [Fintype V] in
theorem right_growth (ht : VertexTransitive X) (e : V) (x z : List (Letters X p))
    (hy : 0 < y.length) {l : List (Letters X p)} (hl : 0 < l.length) :
    RightGrowth ht e (outsideData ht e x (l++y) z) (outsideData ht e x l (y++z))
      (readFrom ht e (frame ht e (x++l)) y) := by
  have hh : shift ht e (endpoint ht e (x++l)) *
      frame ht e (readFrom ht e (frame ht e (x++l)) y) = frame ht e (x++(l++y)) := by
    rw [readFrom,frame_turn _ _ _ hy,align,← List.append_assoc,frame_append ht e (x++l),
      ← mul_assoc,endpoint,← mul_assoc,mul_inv_cancel,one_mul]
  constructor
  · rfl
  · exact ⟨z,aligned_append ht e _ hy z,by simp only [outsideData,hh]⟩
  · simp only [outsideData,← List.append_assoc,endpoint_append ht e (x++l)]
    exact aligned_end ht e _ y
  · simp only [lastMark_read,outsideData,lastMark_append l hy]
  · simp only [outsideData,inside_split hl hy,inside_read]

end LinearCycles.Pieces
end
