module

public import LinearCycles.SelectedSplit
public import LinearCycles.SlotVisit

/-! Read a suffix in a frame determined by its starting vertex. The change acts on the first increment and fixes the root. -/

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

variable (ht : VertexTransitive X) (e : V) (g : Aut X)

def align : Aut X := (shift ht e (g • e))⁻¹ * g

omit [Fintype V] in
theorem align_root : align ht e g • e = e := by
  rw [align,mul_smul,inv_smul_eq_iff,shift_eq]

def readFrom (x : List (Letters X p)) := turn (rotate (align ht e g)) x

omit [Fintype V] in
@[simp] theorem aligned_length (x : List (Letters X p)) : (readFrom ht e g x).length = x.length :=
  turn_length _ _

omit [Fintype V] in
theorem aligned_end (x : List (Letters X p)) :
    shift ht e (g • e) • endpoint ht e (readFrom ht e g x) = g • endpoint ht e x := by
  rw [readFrom,endpoint_turn ht e _ (align_root ht e g),align,mul_smul,smul_inv_smul]

omit [Fintype V] in
theorem aligned_append (hx : 0 < x.length) (z : List (Letters X p)) :
    readFrom ht e g (x++z) = readFrom ht e g x ++ z := by
  cases x with
  | nil => simp at hx
  | cons => rfl

theorem aligned_prob (w : Edge X → ℝ) (x : List (Letters X p)) :
    (model ht e p w).wordProb (readFrom ht e g x) = (model ht e p w).wordProb x :=
  (model ht e p w).word_turn (preserved ht e p w _ (align_root ht e g)) x

theorem aligned_mean (w : Edge X → ℝ) (n : ℕ) (F : List (Letters X p) → ℝ) :
    (model ht e p w).keptAvg n (fun z => F (readFrom ht e g z)) =
      (model ht e p w).keptAvg n F :=
  (model ht e p w).kept_turn (preserved ht e p w _ (align_root ht e g)) n F

end LinearCycles.Pieces
end
