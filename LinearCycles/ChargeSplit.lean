module

public import LinearCycles.ReadHits

/-! Split the test into the earlier charge and the next encounter. The former depends only on the previously read word. The latter is read in the newly exposed portion. -/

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

def nextHit (ht : VertexTransitive X) (e : V) (p : Plan) (M : ℝ) (d : ℕ)
    (f : V → ℝ) (dir : Bool) (i : ℕ) : WordTest X p :=
  fun g x => hitCharge ht e p M d f dir i g x * edgeHit ht e p f dir g x

variable (ht : VertexTransitive X) (e : V) (M : ℝ) (d : ℕ) (f : V → ℝ)
variable (g : Aut X)

omit [Fintype V] in
theorem charge_prefix (hi : i ≤ x.length) (y : List (Letters X p)) :
    hitCharge ht e p M d f true i g (x++y) = hitCharge ht e p M d f true i g x := by
  apply charge_agree
  intro a ha ha'
  simp only [readHits,readIndex,ite_true,earlier_visit ht e (by omega : a-1 < x.length)]

omit [Fintype V] in
theorem charge_suffix (x : List (Letters X p)) (hi : i ≤ y.length) :
    hitCharge ht e p M d f false i g (x++y) =
      hitCharge ht e p M d f false i (g * frame ht e x) y := by
  apply charge_agree
  intro a ha ha'
  simp only [readHits,readIndex,Bool.false_eq_true,ite_false,List.length_append,
    show x.length + y.length - a = x.length + (y.length-a) by omega,
    later_visit ht e x (by omega : y.length-a < y.length),mul_smul]

omit [Fintype V] in
theorem hit_forward (hi : x.length = i) (hy : 0 < y.length) :
    nextHit ht e p M d f true i g (x++y) =
      hitCharge ht e p M d f true i g x * edgeHit ht e p f true (g * frame ht e x) y := by
  rw [nextHit,charge_prefix ht e M d f g hi.ge]
  simp only [edgeHit,ite_true,final_append _ _ _ _ _ hy,mul_smul]

omit [Fintype V] in
theorem hit_reverse (hx : 0 < x.length) (hi : y.length = i) :
    nextHit ht e p M d f false i g (x++y) =
      edgeHit ht e p f false g x * hitCharge ht e p M d f false i (g * frame ht e x) y := by
  rw [nextHit,charge_suffix ht e M d f g x hi.ge,mul_comm]
  simp only [edgeHit,Bool.false_eq_true,ite_false,initial_append _ _ _ hx]

omit [Fintype V] in
theorem hits_edge (dir : Bool) (hx : x.length = n) (hn : 0 < n) :
    readHits ht e f dir g x n = edgeHit ht e p f dir g x := by
  subst n
  cases dir <;> simp only [readIndex,readHits,edgeHit,ite_true,Bool.false_eq_true,
    ite_false,Nat.sub_self,first_visit,last_visit ht e hn]

end LinearCycles.Pieces
end
