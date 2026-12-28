module

public import LinearCycles.OutsideData
public import LinearCycles.TagAppend

/-! Reveal internal tags at a split. In particular the new hidden total is determined by the old total and the newly read data. -/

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

omit [Fintype V] in
theorem lastMark_append (x : List (Letters X p)) (hy : 0 < y.length) :
    lastMark (x++y) = lastMark y := by
  induction y using List.reverseRecOn with
  | nil => simp at hy
  | append_singleton y a _ =>
    rcases a with ⟨a,u⟩
    rw [← List.append_assoc,last_mark,last_mark]

omit [Fintype V] in
theorem lastMark_read (ht : VertexTransitive X) (e : V) (g : Aut X) (x : List (Letters X p)) :
    lastMark (readFrom ht e g x) = lastMark x := by
  cases x with
  | nil => rfl
  | cons a x =>
    cases x with
    | nil => rfl
    | cons b y =>
      change lastMark ([_]++b::y) = lastMark ([a]++b::y)
      rw [lastMark_append _ (by simp),lastMark_append _ (by simp)]

omit [Fintype V] in
theorem inside_read (ht : VertexTransitive X) (e : V) (g : Aut X) (x : List (Letters X p)) :
    insideCost (readFrom ht e g x) = insideCost x := by
  simp only [insideCost,readFrom,turn_length,
    show mark (X := X) (p := p) = label sizeOfMark from rfl,tag_turn]

omit [Fintype V] in
theorem tag_seam (hx : 0 < x.length) (y : List (Letters X p)) :
    atTag (mark (p := p)) (x++y) (x.length-1) = sizeOfMark (lastMark x) := by
  induction x using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton x a _ =>
    rcases a with ⟨a,t⟩
    rw [last_mark,atTag,List.length_append,List.length_singleton,Nat.add_sub_cancel,part,
      List.take_append_of_le_length (by simp),List.take_of_length_le (by simp),List.drop_left]
    rfl

omit [Fintype V] in
theorem inside_split (hx : 0 < x.length) (hy : 0 < y.length) :
    insideCost (x++y) = insideCost x + sizeOfMark (lastMark x) + insideCost y := by
  have hh := tax_append (mark (p := p)) hx hy
  rw [tag_seam hx] at hh
  apply Nat.cast_injective (R := ℝ)
  simpa only [insideCost,Nat.cast_sum,Nat.cast_add,taxSum] using hh

end LinearCycles.Pieces
end
