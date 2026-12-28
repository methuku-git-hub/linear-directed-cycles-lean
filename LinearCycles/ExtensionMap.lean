module

public import LinearCycles.Inward
public import LinearCycles.PriceGrowth
public import LinearCycles.ChargeImage

/-! Under a common exterior each left extension is determined by the added word. On the right the new starting vertex and new seam tag are also needed. -/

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

def addLeft (i m : ℕ) (o : CutWord X p R c) := readLeft i m (List.ofFn o.2)
def addRight (ht : VertexTransitive X) (e : V) (j m : ℕ) (o : CutWord X p R c) :=
  readRight ht e j m (List.ofFn o.2)

variable (h : CoreClass ht e p R c w C n (i,j) A) (hm : 0 < m) (hl : i+j+m < R)
include h hm hl

omit hm in
theorem CoreClass.more_left : (i+m,j) ∈ zones R n := by
  obtain ⟨ha,hb,_⟩ := mem_zones.mp h.index
  exact mem_zones.mpr ⟨ha.trans (Nat.le_add_right _ _),hb,by show i+m+j < R; omega⟩

omit hm in
theorem CoreClass.more_right : (i,j+m) ∈ zones R n := by
  obtain ⟨ha,hb,_⟩ := mem_zones.mp h.index
  exact mem_zones.mpr ⟨ha,hb.trans (Nat.le_add_right _ _),by show i+(j+m) < R; omega⟩

omit h [Fintype V] in
theorem left_coords (ht : VertexTransitive X) (e : V) (o : CutWord X p R c) :
    let d := cutExterior ht e p R c
    let y := addLeft i m o
    LeftGrowth (d (i,j) o).2 (d (i+m,j) o).2 y ∧ y.length = m ∧
      (d (i+m,j) o).2.left.drop i = y := by
  have hh : i+j+m < (List.ofFn o.2).length := by simpa using hl
  obtain ⟨hg,hy⟩ := inward_left ht e hm hh
  have hu := (outside_lengths ht e (i := i) (j := j) (x := List.ofFn o.2) (by omega)).1
  refine ⟨hg,hy,?_⟩
  change (exterior ht e (i+m) j (List.ofFn o.2)).left.drop i = _
  rw [hg.left,List.drop_append_of_le_length hu.ge,List.drop_of_length_le hu.le,List.nil_append]
  rfl

omit h [Fintype V] in
theorem right_coords (ht : VertexTransitive X) (e : V) (o : CutWord X p R c) :
    let d := cutExterior ht e p R c
    let y := addRight ht e j m o
    RightGrowth ht e (d (i,j) o).2 (d (i,j+m) o).2 y ∧ y.length = m ∧
      (d (i,j+m) o).2.right.take m = y := by
  have hh : i+j+m < (List.ofFn o.2).length := by simpa using hl
  obtain ⟨hg,hy⟩ := inward_right ht e hm hh
  obtain ⟨z,hz,_⟩ := hg.right
  refine ⟨hg,hy,?_⟩
  change (exterior ht e i (j+m) (List.ofFn o.2)).right.take m = _
  rw [hz,List.take_append_of_le_length hy.ge,List.take_of_length_le hy.le]
  rfl

theorem CoreClass.left_unique (ho : o ∈ A) (ho' : o' ∈ A) (he : addLeft i m o = addLeft i m o') :
    cutExterior ht e p R c (i+m,j) o = cutExterior ht e p R c (i+m,j) o' := by
  have h₁ := (left_coords hm hl ht e o).1
  have h₂ := (left_coords hm hl ht e o').1
  have hs := h.same o ho o' ho'
  have hf := congrArg Prod.fst hs
  rw [hs,he] at h₁
  exact Prod.ext hf (h₁.unique h₂)

theorem CoreClass.right_unique (ho : o ∈ A) (ho' : o' ∈ A) (he : addRight ht e j m o = addRight ht e j m o')
    (hb : (cutExterior ht e p R c (i,j+m) o).2.base = (cutExterior ht e p R c (i,j+m) o').2.base)
    (hs' : (cutExterior ht e p R c (i,j+m) o).2.seam = (cutExterior ht e p R c (i,j+m) o').2.seam) :
    cutExterior ht e p R c (i,j+m) o = cutExterior ht e p R c (i,j+m) o' := by
  have h₁ := (right_coords hm hl ht e o).1
  have h₂ := (right_coords hm hl ht e o').1
  have hs := h.same o ho o' ho'
  have hf := congrArg Prod.fst hs
  rw [hs,he] at h₁
  exact Prod.ext hf (h₁.unique h₂ hb hs')

end LinearCycles.Pieces
end
