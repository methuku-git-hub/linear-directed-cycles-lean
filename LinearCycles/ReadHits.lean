module

public import LinearCycles.VisitFrames
public import LinearCycles.PayReverse

/-! Read the sequence of slot counts from either end. Its exponential charges respect the change of frame and ignore the final tag. -/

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
open Encounters
variable {N D : ℕ} {M c₀ : ℝ} {dir : Bool}
variable {f : V → ℝ} {τ : List (Letters X p) → ℝ}
variable {P Q U : Aut X → List (Letters X p) → ℝ}

def readIndex (dir : Bool) (l i : ℕ) := if dir then i-1 else l-i

def readHits (ht : VertexTransitive X) (e : V) (f : V → ℝ) (dir : Bool)
    (g : Aut X) (x : List (Letters X p)) (i : ℕ) :=
  ∑ a : Fin (p.radius+3), f (g • slotVisit ht e p (readIndex dir x.length i) a.val x)

def hitCharge (ht : VertexTransitive X) (e : V) (p : Plan) (M : ℝ) (d : ℕ)
    (f : V → ℝ) (dir : Bool) (i : ℕ) : WordTest X p :=
  fun g x => Encounters.charge M d (readHits ht e f dir g x) i

def edgeHit (ht : VertexTransitive X) (e : V) (p : Plan) (f : V → ℝ) (dir : Bool) : WordTest X p :=
  fun g x => ∑ a : Fin (p.radius+3),
    f (g • (if dir then finalAt ht e p.radius a.val x else initial e p.radius a.val x))

omit [Fintype V] in
theorem hits_aligned (ht : VertexTransitive X) (e : V) (f : V → ℝ) (dir : Bool)
    (g : Aut X) (x : List (Letters X p)) :
    readHits ht e f dir (shift ht e (g • e)) (readFrom ht e g x) = readHits ht e f dir g x := by
  funext i
  simp only [readHits,aligned_length,aligned_visit]

omit [Fintype V] in
theorem hits_free (ht : VertexTransitive X) (e : V) (f : V → ℝ) (dir : Bool) (g : Aut X) :
    FreeTag (readHits (p := p) ht e f dir g) := by
  intro x a t u
  funext i
  simp only [readHits,List.length_append,List.length_singleton,free_visit ht e _ _ x a t u]

omit [Fintype V] in
theorem charge_covariant (ht : VertexTransitive X) (e : V) (p : Plan) (M : ℝ) (d : ℕ)
    (f : V → ℝ) (dir : Bool) (i : ℕ) :
    Covariant ht e (hitCharge ht e p M d f dir i) := by
  intro g x
  rw [hitCharge,hitCharge,hits_aligned]

omit [Fintype V] in
theorem charge_free (ht : VertexTransitive X) (e : V) (p : Plan) (M : ℝ) (d : ℕ)
    (f : V → ℝ) (dir : Bool) (i : ℕ) (g : Aut X) :
    FreeTag (hitCharge ht e p M d f dir i g) := by
  intro x a t u
  rw [hitCharge,hitCharge,hits_free _ _ _ _ _ x a t u]

omit [Fintype V] in
theorem edge_covariant (ht : VertexTransitive X) (e : V) (p : Plan) (f : V → ℝ) (dir : Bool) :
    Covariant ht e (edgeHit ht e p f dir) := by
  intro g x
  cases dir <;>
    simp only [edgeHit,ite_true,Bool.false_eq_true,ite_false,readFrom,
      initial_turn _ _ _ _ (align_root ht e g),final_turn _ _ _ _ _ (align_root ht e g)] <;>
    simp only [align,mul_smul,smul_inv_smul]

variable (ht : VertexTransitive X) (e : V) (hf : ∀ v, 0 ≤ f v)
include hf

omit [Fintype V] in
theorem hits_nn (dir : Bool) (g : Aut X) (x : List (Letters X p)) (i : ℕ) :
    0 ≤ readHits ht e f dir g x i := sum_nonneg fun _ _ => hf _

omit [Fintype V] in
theorem edge_nn (p : Plan) (dir : Bool) (g : Aut X) (x : List (Letters X p)) :
    0 ≤ edgeHit ht e p f dir g x := sum_nonneg fun _ _ => hf _

omit [Fintype V] in
theorem hitCharge_nn (p : Plan) (M : ℝ) (d : ℕ) (dir : Bool) (i : ℕ)
    (g : Aut X) (x : List (Letters X p)) :
    0 ≤ hitCharge ht e p M d f dir i g x := Encounters.charge_nn _ _ (hits_nn ht e hf dir g x) i

end LinearCycles.Pieces
end
