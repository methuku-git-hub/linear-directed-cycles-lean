module

public import LinearCycles.RawLetter

/-! Read a word by multiplying changes of frame. Each letter starts at the
root in its own frame, and the next frame sends the root to its endpoint. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

variable (ht : VertexTransitive X) (e : V)
variable {a : Letter X T} {x y : List (Letter X T)}

def step (a : Letter X T) : Aut X :=
  a.1.2 * Model.shift ht e (a.1.2⁻¹ • a.1.1.2)

def frame (x : List (Letter X T)) : Aut X :=
  (x.map (step ht e)).prod

def endpoint (x : List (Letter X T)) := frame ht e x • e

omit [Fintype V] [Fintype T] in
theorem step_root (a : Letter X T) : step ht e a • e = a.1.1.2 := by
  rw [step,mul_smul,Model.shift_eq,smul_inv_smul]

omit [Fintype V] [Fintype T] in
theorem step_rotate (g : Aut X) (a : Letter X T) :
    step ht e (rotate g a) = g * step ht e a := by
  change g*a.1.2 * Model.shift ht e ((g*a.1.2)⁻¹ • (g • a.1.1.2)) = _
  rw [mul_inv_rev,mul_smul,inv_smul_smul,mul_assoc]
  rfl

omit [Fintype V] [Fintype T] in
theorem frame_append (x y : List (Letter X T)) :
    frame ht e (x++y) = frame ht e x * frame ht e y := by
  simp [frame]

omit [Fintype V] [Fintype T] in
theorem frame_cons (a : Letter X T) (x : List (Letter X T)) :
    frame ht e (a::x) = step ht e a * frame ht e x := by
  simp [frame]

omit [Fintype V] [Fintype T] in
theorem endpoint_append (x y : List (Letter X T)) :
    endpoint ht e (x++y) = frame ht e x • endpoint ht e y := by
  rw [endpoint,endpoint,frame_append,mul_smul]

omit [Fintype V] [Fintype T] in
theorem endpoint_one (a : Letter X T) : endpoint ht e [a] = a.1.1.2 := by
  simp [endpoint,frame,step_root]

omit [Fintype V] [Fintype T] in
theorem frame_turn (g : Aut X) {x : List (Letter X T)} (hx : 0 < x.length) :
    frame ht e (turn (rotate g) x) = g * frame ht e x := by
  cases x with
  | nil => simp at hx
  | cons a x => rw [turn,frame_cons,frame_cons,step_rotate,mul_assoc]

omit [Fintype V] [Fintype T] in
theorem endpoint_turn (g : Aut X) (hg : g • e = e) (x : List (Letter X T)) :
    endpoint ht e (turn (rotate g) x) = g • endpoint ht e x := by
  by_cases hx : 0 < x.length
  · rw [endpoint,endpoint,frame_turn _ _ _ hx,mul_smul]
  rw [List.length_eq_zero_iff.mp (by omega : x.length = 0)]
  simp [turn,endpoint,frame,hg]

end LinearCycles.Pieces
end
