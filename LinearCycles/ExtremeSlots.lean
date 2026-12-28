module

public import LinearCycles.RawSlots

/-! Reading the first and last piece in a word, with the action of a prefix
on the final frame. A change of the initial frame moves both observed slots. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

variable (ht : VertexTransitive X) (e : V)
variable {a : Letter X T} {x y : List (Letter X T)}
variable (r : ℕ) (i : ℕ)

def initial (e : V) (r i : ℕ) : List (Letter X T) → V
  | [] => e
  | a::_ => slot e r a i

def finalAt (ht : VertexTransitive X) (e : V) (r i : ℕ) : List (Letter X T) → V
  | [] => e
  | [a] => slot e r a i
  | a::b::t => step ht e a • finalAt ht e r i (b::t)

omit [Fintype V] [Fintype T] in
theorem initial_append (hx : 0 < x.length) (y : List (Letter X T)) :
    initial e r i (x++y) = initial e r i x := by
  cases x with
  | nil => simp at hx
  | cons => rfl

omit [Fintype V] [Fintype T] in
theorem initial_turn (g : Aut X) (hg : g • e = e) (x : List (Letter X T)) :
    initial e r i (turn (rotate g) x) = g • initial e r i x := by
  cases x with
  | nil => exact hg.symm
  | cons a x => exact slot_rotate g hg r a i

omit [Fintype V] [Fintype T] in
theorem final_turn (g : Aut X) (hg : g • e = e) (x : List (Letter X T)) :
    finalAt ht e r i (turn (rotate g) x) = g • finalAt ht e r i x := by
  cases x with
  | nil => exact hg.symm
  | cons a x =>
    cases x with
    | nil => exact slot_rotate g hg r a i
    | cons b t =>
      rw [turn,finalAt,finalAt,step_rotate,mul_smul]

omit [Fintype V] [Fintype T] in
theorem final_cons (a : Letter X T) (hx : 0 < x.length) :
    finalAt ht e r i (a::x) = step ht e a • finalAt ht e r i x := by
  cases x with
  | nil => simp at hx
  | cons => rfl

omit [Fintype V] [Fintype T] in
theorem final_append (x : List (Letter X T)) (hy : 0 < y.length) :
    finalAt ht e r i (x++y) = frame ht e x • finalAt ht e r i y := by
  induction x with
  | nil => simp [frame]
  | cons a x ih =>
    rw [List.cons_append,final_cons _ _ _ _ _ (by simp; omega),ih,frame_cons,mul_smul]

end LinearCycles.Pieces
end
