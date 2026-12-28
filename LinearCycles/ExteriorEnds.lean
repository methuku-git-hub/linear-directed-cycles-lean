module

public import LinearCycles.ShortExterior
public import LinearCycles.RightClass

/-! Every admissible exterior determines the translated endpoints for every final cut. The suffix is recorded in the frame restored at its first vertex. -/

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

variable {a₀ : Fin (c.right+1)}

def leftEnd (ht : VertexTransitive X) (e : V) (o : CutWord X p R c) :=
  leftVertex ht e p R o.1.val o.2

def rightEnd (ht : VertexTransitive X) (e : V) (a₀ : Fin (c.right+1)) (o : CutWord X p R c) :=
  vertex ht e p R (R-a₀.val) o.2

omit [Fintype V] in
theorem aligned_take (ht : VertexTransitive X) (e : V) (g : Aut X) (x : List (Letters X p)) (i : ℕ) :
    (readFrom ht e g x).take i = readFrom ht e g (x.take i) := by
  cases x <;> cases i <;> rfl

omit [Fintype V] in
theorem exterior_suffix (ht : VertexTransitive X) (e : V) (x : List (Letters X p))
    (hi : i+j ≤ x.length) (hm : x.length-j ≤ m) :
    shift ht e (exterior ht e i j x).base • endpoint ht e
      ((exterior ht e i j x).right.take (m-(x.length-j))) = position ht e m x := by
  simp only [exterior,outsideData,cut_prefix _ (by omega : i ≤ x.length-j),aligned_take]
  rw [position_eq ht e x hm,part,List.drop_take]
  exact aligned_end ht e _ _

omit [Fintype V] in
theorem cut_frozen (hf : FitsCore R c d) (a₀ : Fin (c.right+1))
    (he : cutExterior ht e p R c d o = cutExterior ht e p R c d o') :
    leftEnd ht e o = leftEnd ht e o' ∧ rightEnd ht e a₀ o = rightEnd ht e a₀ o' := by
  obtain ⟨hl,hr,hi,_⟩ := hf
  have ho : o.1 = o'.1 := (congrArg Prod.fst he : (cutExterior ht e p R c d o).1 = _)
  have hy : exterior ht e d.1 d.2 (List.ofFn o.2) =
      exterior ht e d.1 d.2 (List.ofFn o'.2) := congrArg Prod.snd he
  constructor
  · have h₁ := congrArg (fun y => y.left.take (o.1.val+1)) hy
    simp only [exterior,outsideData,List.take_take,min_eq_left (by omega : o.1.val+1 ≤ d.1)] at h₁
    unfold leftEnd leftVertex vertex position
    rw [h₁,ho]
  have hr' (y : CutWord X p R c) := exterior_suffix ht e (List.ofFn y.2)
      (i := d.1) (j := d.2) (m := R-a₀.val)
      (by simp; omega) (by rw [List.length_ofFn]; omega)
  unfold rightEnd vertex
  rw [← hr' o,← hr' o',hy,List.length_ofFn,List.length_ofFn]

end LinearCycles.Pieces
end
