module

public import LinearCycles.ConditionalDistance

/-! A visit is unchanged by the last mark. Under translation by a rooted change of frame, or after removing an initial segment, the same visit is read in the corresponding coordinates. -/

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
open Cuts Extraction
variable {c : Window} {A : Finset (CutWord X p R c)} {d : ℕ × ℕ}
variable {Z : Fin (c.left+1) × Outside X p} {o : CutWord X p R c}
variable {E' E'' : Outside X p} {d' : ℕ × ℕ} {a' : ℝ}
variable {F : List (Letters X p) → ℝ} {o' : CutWord X p R c}
variable {G : V → List (Letters X p) → ℝ} {v : V} {z₀ : Option p.sizes}
variable {a₀ : Fin (p.radius+3)} {v₀ : V}

variable (ht : VertexTransitive X) (e : V)

omit [Fintype V] in
theorem free_visit (i k : ℕ) : FreeTag (slotVisit ht e p i k) := by
  intro x a t u
  by_cases h : i+1 ≤ x.length
  · simp only [slotVisit,List.take_append_of_le_length h]
  rw [slotVisit,slotVisit,List.take_of_length_le (by simp; omega),List.take_of_length_le (by simp; omega)]
  exact free_final ht e _ _ x a t u

omit [Fintype V] in
theorem aligned_visit (g : Aut X) (x : List (Letters X p)) (i k : ℕ) :
    shift ht e (g • e) • slotVisit ht e p i k (readFrom ht e g x) = g • slotVisit ht e p i k x := by
  have he : (readFrom ht e g x).take (i+1) = readFrom ht e g (x.take (i+1)) := by
    cases x <;> rfl
  rw [slotVisit,he,slotVisit,readFrom,final_turn ht e _ _ _ (align_root ht e g),
    align,mul_smul,smul_inv_smul]

omit [Fintype V] in
theorem earlier_visit (hi : i < x.length) (k : ℕ) (y : List (Letters X p)) :
    slotVisit ht e p i k (x++y) = slotVisit ht e p i k x := by
  rw [slotVisit,slotVisit,List.take_append_of_le_length hi]

omit [Fintype V] in
theorem later_visit (x : List (Letters X p)) (hi : i < y.length) (k : ℕ) :
    slotVisit ht e p (x.length+i) k (x++y) = frame ht e x • slotVisit ht e p i k y := by
  rw [slotVisit,slotVisit,Nat.add_assoc,List.take_length_add_append,
    final_append _ _ _ _ _ (by simp; omega)]

omit [Fintype V] in
theorem last_visit (hx : 0 < x.length) (k : ℕ) :
    slotVisit ht e p (x.length-1) k x = finalAt ht e p.radius k x := by
  rw [slotVisit,Nat.sub_add_cancel hx,List.take_length]

omit [Fintype V] in
theorem first_visit (x : List (Letters X p)) (k : ℕ) :
    slotVisit ht e p 0 k x = initial e p.radius k x := by cases x <;> rfl

end LinearCycles.Pieces
end
