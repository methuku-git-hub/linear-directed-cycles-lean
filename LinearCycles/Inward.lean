module

public import LinearCycles.ExtensionData

/-! Identify the left and right extensions as actual consecutive letters of the word in their initial frames. -/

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
variable (ht : VertexTransitive X) (e : V)

omit [Fintype V] in
theorem pieces_join (x : List (Letters X p)) (hi : i ≤ k) (hj : k ≤ l) :
    part x i k ++ part x k l = part x i l := by
  apply List.append_cancel_left (as := x.take i)
  rw [← List.append_assoc,cut_prefix _ hi,cut_prefix _ hj,cut_prefix _ (hi.trans hj)]

omit [Fintype V] in
theorem pieces_suffix (x : List (Letters X p)) (hi : i ≤ k) :
    part x i k ++ x.drop k = x.drop i := by
  apply List.append_cancel_left (as := x.take i)
  rw [← List.append_assoc,cut_prefix _ hi,List.take_append_drop,List.take_append_drop]

def readLeft (i m : ℕ) (x : List (Letters X p)) := part x i (i+m)

def readRight (j m : ℕ) (x : List (Letters X p)) :=
  readFrom ht e (frame ht e (x.take (x.length-(j+m)))) (part x (x.length-(j+m)) (x.length-j))

omit [Fintype V] in
theorem inward_left (hm : 0 < m) (hl : i+j+m < x.length) :
    LeftGrowth (exterior ht e i j x) (exterior ht e (i+m) j x) (readLeft i m x) ∧
      (readLeft i m x).length = m := by
  have hy : (readLeft i m x).length = m := by
    rw [readLeft,part_length _ _ (by omega),Nat.add_sub_cancel_left]
  have hh := left_growth ht e (x.take i) (x.drop (x.length-j)) (hm.trans_eq hy.symm)
    (show 0 < (part x (i+m) (x.length-j)).length by rw [part_length _ _ (by omega)]; omega)
  unfold readLeft at hh
  rw [pieces_join _ (by omega) (by omega),cut_prefix _ (by omega)] at hh
  exact ⟨hh,hy⟩

omit [Fintype V] in
theorem inward_right (hm : 0 < m) (hl : i+j+m < x.length) :
    RightGrowth ht e (exterior ht e i j x) (exterior ht e i (j+m) x) (readRight ht e j m x) ∧
      (readRight ht e j m x).length = m := by
  have hy : (part x (x.length-(j+m)) (x.length-j)).length = m := by
    rw [part_length _ _ (by omega)]
    omega
  have hh := right_growth ht e (x.take i) (x.drop (x.length-j)) (hm.trans_eq hy.symm)
    (show 0 < (part x i (x.length-(j+m))).length by rw [part_length _ _ (by omega)]; omega)
  rw [pieces_join _ (by omega) (by omega),cut_prefix _ (by omega),pieces_suffix _ (by omega)] at hh
  exact ⟨hh,(aligned_length _ _ _ _).trans hy⟩

end LinearCycles.Pieces
end
