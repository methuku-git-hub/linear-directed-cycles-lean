module

public import LinearCycles.CorePoint

/-! A family of labeled visits read from one end of a word. The index type is arbitrary so the same labels can be used after restricting the word or reversing the order of reading. -/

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
variable {β J : ℕ → ℝ}
variable {δ B σ : ℝ} {S : Finset V} {W : Kernel V}
variable {K : ℕ} {I : Type} {U₀ : Finset I} {z₁ : I → V}
variable {ω : ℝ} {v' : V}
open Tests
variable {z₂ : V} {a₂ : Pair p.radius} {η : ℝ}
variable {Z₁ : Finset I} {pos : I → ℕ} {slotNo : I → Fin (p.radius+3)} {label : I → V}
variable {q₁ : ℝ} {a₃ : I}

def Apart (U : Finset I) (pos : I → ℕ) (D : ℕ) :=
  ∀ a ∈ U, ∀ b ∈ U, a ≠ b → pos a + D ≤ pos b ∨ pos b + D ≤ pos a

def markTest (ht : VertexTransitive X) (e : V) (p : Plan)
    (U : Finset I) (pos : I → ℕ) (slotNo : I → Fin (p.radius+3))
    (label : I → V) (dir : Bool) : WordTest X p :=
  fun g x => ∏ a ∈ U, atVertex (label a)
    (g • slotVisit ht e p (readIndex dir x.length (pos a)) (slotNo a).val x)

omit [Fintype V] in
theorem marks_nn (ht : VertexTransitive X) (e : V) (p : Plan)
    (U : Finset I) (pos : I → ℕ) (slotNo : I → Fin (p.radius+3))
    (label : I → V) (dir : Bool) (g : Aut X) (x : List (Letters X p)) :
    0 ≤ markTest ht e p U pos slotNo label dir g x :=
  prod_nonneg fun _ _ => (atVertex_unit _ _).1

omit [Fintype V] in
theorem marks_le (ht : VertexTransitive X) (e : V) (p : Plan)
    (U : Finset I) (pos : I → ℕ) (slotNo : I → Fin (p.radius+3))
    (label : I → V) (dir : Bool) (g : Aut X) (x : List (Letters X p)) :
    markTest ht e p U pos slotNo label dir g x ≤ 1 :=
  prod_le_one₀ (fun _ _ => (atVertex_unit _ _).1) (fun _ _ => (atVertex_unit _ _).2)

omit [Fintype V] in
theorem marks_covariant (ht : VertexTransitive X) (e : V) (p : Plan)
    (U : Finset I) (pos : I → ℕ) (slotNo : I → Fin (p.radius+3)) (label : I → V) (dir : Bool) :
    Covariant ht e (markTest ht e p U pos slotNo label dir) := by
  intro g x
  simp only [markTest,aligned_length,aligned_visit]

omit [Fintype V] in
theorem marks_free (ht : VertexTransitive X) (e : V) (p : Plan)
    (U : Finset I) (pos : I → ℕ) (slotNo : I → Fin (p.radius+3))
    (label : I → V) (dir : Bool) (g : Aut X) :
    FreeTag (markTest ht e p U pos slotNo label dir g) := by
  intro x a t u
  simp only [markTest,List.length_append,List.length_singleton,free_visit ht e _ _ x a t u]

omit [Fintype V] in
theorem edgePoint_covariant (ht : VertexTransitive X) (e : V) (p : Plan) (dir : Bool)
    (a : Fin (p.radius+3)) (v : V) : Covariant ht e (edgePoint ht e p dir a v) := by
  intro g x
  cases dir <;>
    simp only [edgePoint,ite_true,Bool.false_eq_true,ite_false,readFrom,
      initial_turn _ _ _ _ (align_root ht e g),final_turn _ _ _ _ _ (align_root ht e g)] <;>
    simp only [align,mul_smul,smul_inv_smul]

variable (ht : VertexTransitive X) (e : V) (slotNo : I → Fin (p.radius+3)) (label : I → V)
    (g : Aut X) (hp : ∀ a ∈ U₀, 1 ≤ pos a ∧ pos a ≤ i)
include hp

omit [Fintype V] in
theorem marks_prefix (hi : i ≤ x.length) (y : List (Letters X p)) :
    markTest ht e p U₀ pos slotNo label true g (x++y) = markTest ht e p U₀ pos slotNo label true g x := by
  refine prod_congr rfl fun a ha => ?_
  have := hp a ha
  simp only [readIndex,ite_true,earlier_visit ht e (by omega : pos a-1 < x.length)]

omit [Fintype V] in
theorem marks_suffix (x : List (Letters X p)) (hi : i ≤ y.length) :
    markTest ht e p U₀ pos slotNo label false g (x++y) =
      markTest ht e p U₀ pos slotNo label false (g * frame ht e x) y := by
  refine prod_congr rfl fun a ha => ?_
  have := hp a ha
  simp only [readIndex,Bool.false_eq_true,ite_false,List.length_append,
    show x.length + y.length - pos a = x.length + (y.length-pos a) by omega,
    later_visit ht e x (by omega : y.length-pos a < y.length),mul_smul]

end LinearCycles.Pieces
end
