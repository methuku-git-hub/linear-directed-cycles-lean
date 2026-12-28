module

public import LinearCycles.MarkPositions

/-! Split away the last marked gap. For either reading order the mark at its far edge becomes a single prescribed slot. -/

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

variable (ht : VertexTransitive X) (e : V) (slotNo : I → Fin (p.radius+3))
    (label : I → V) (g : Aut X) (ha : a₃ ∈ U₀)
    (hp : ∀ a ∈ U₀.erase a₃, 1 ≤ pos a ∧ pos a ≤ i)
    (hm : pos a₃ = i+j) (hj : 0 < j)
include ha hp hm hj

omit [Fintype V] in
theorem mark_forward (hx : x.length = i) (hy : y.length = j) :
    markTest ht e p U₀ pos slotNo label true g (x++y) =
      markTest ht e p (U₀.erase a₃) pos slotNo label true g x *
        edgePoint ht e p true (slotNo a₃) (label a₃) (g * frame ht e x) y := by
  rw [← marks_prefix ht e slotNo label g hp hx.ge y]
  unfold markTest
  rw [← prod_erase_mul _ _ ha]
  congr 1
  simp only [edgePoint,readIndex,ite_true,hm,show i+j-1 = (x++y).length-1 by simp [hx,hy],
    last_visit ht e (by simp [hx,hy]; omega : 0 < (x++y).length),
    final_append _ _ _ _ _ (by omega : 0 < y.length),mul_smul]

omit [Fintype V] in
theorem mark_reverse (hx : x.length = j) (hy : y.length = i) :
    markTest ht e p U₀ pos slotNo label false g (x++y) =
      edgePoint ht e p false (slotNo a₃) (label a₃) g x *
        markTest ht e p (U₀.erase a₃) pos slotNo label false (g * frame ht e x) y := by
  rw [← marks_suffix ht e slotNo label g hp x hy.ge]
  unfold markTest
  rw [← mul_prod_erase _ _ ha]
  congr 1
  simp only [edgePoint,readIndex,Bool.false_eq_true,ite_false,List.length_append,hx,hy,hm,
    show j+i-(i+j) = 0 by omega,first_visit,initial_append _ _ _ (by omega : 0 < x.length)]

end LinearCycles.Pieces
end
