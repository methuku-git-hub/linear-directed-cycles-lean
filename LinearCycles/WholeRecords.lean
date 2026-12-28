module

public import LinearCycles.TailRecords
public import LinearCycles.TrimmedRecords

/-! For a short cut walk and for a fresh tail retain the entire word. These two constructions have zero loss. -/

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

open Tests Sampling
variable (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
variable (hp : 0 < (model ht e p w).sigma n)

def tailPaths (hp : 0 < (model ht e p w).sigma n) :
    Paths X (tailKernel ht e p w n) (Aut X × Word X p n) :=
  Paths.orbit ((model ht e p w).transition_st ht (framed ht e p w) hp)
    (freshLaw _ hp).nonneg (fun u v =>
      (Paths.translates_full X (freshLaw _ hp) (fun _ => e) (tailEnd ht e) u v).trans_le
        (tail_stationary ht e p w hp u v).le)

theorem tail_loss : (tailPaths ht e p w hp).loss = 0 := by
  refine (Paths.orbit_loss ((model ht e p w).transition_st ht (framed ht e p w) hp)
    (freshLaw _ hp).nonneg (fun u v =>
      (Paths.translates_full X (freshLaw _ hp) (fun _ => e) (tailEnd ht e) u v).trans_le
        (tail_stationary ht e p w hp u v).le)).trans ?_
  rw [Law.norm,sub_self,mul_zero]

theorem tail_ends {u v : V} {z : Aut X × Word X p n}
    (hz : (tailPaths ht e p w hp).value u v z ≠ 0) :
    z.1 • e = u ∧ z.1 • tailEnd ht e z.2 = v ∧ (freshLaw _ hp).mass z.2 ≠ 0 :=
  Paths.orbit_ends _ _ _ hz

variable (R : ℕ) (c : Window)

abbrev WholeRecord (X : Digraph V) (p : Plan) (R : ℕ) (c : Window) :=
  (_ : Fin (c.right+1)) × TransCut X p R c

def wholeCut (a₀ : Fin (c.right+1)) : Paths X (cutAt ht e p R c w a₀) (TransCut X p R c) :=
  Paths.allRecords ht (cutLaw ht e p R c w) (leftEnd ht e) (rightEnd ht e a₀)

def wholePaths : Paths X (trimmed ht e p R c w) (WholeRecord X p R c) :=
  Paths.mixture (wholeCut ht e p w R c) (flat _).nonneg (flat _).norm

theorem whole_loss : (wholePaths ht e p w R c).loss = 0 := by
  refine (Paths.mixture_loss (wholeCut ht e p w R c) (flat _).nonneg (flat _).norm).trans ?_
  have he (i : Fin (c.right+1)) : (wholeCut ht e p w R c i).loss = 0 :=
    Paths.allRecords_loss ht (cutLaw ht e p R c w) (leftEnd ht e) (rightEnd ht e i)
  simp [he]

theorem whole_ends {u v : V} {z : WholeRecord X p R c}
    (hz : (wholePaths ht e p w R c).value u v z ≠ 0) :
    z.2.1 • leftEnd ht e z.2.2 = u ∧ z.2.1 • rightEnd ht e z.1 z.2.2 = v ∧
      (cutLaw ht e p R c w).mass z.2.2 ≠ 0 := by
  have hh : (wholeCut ht e p w R c z.1).value u v z.2 ≠ 0 := right_ne_zero_of_mul hz
  exact Paths.orbit_ends (cut_stochastic ht e p R c w z.1) (cutLaw ht e p R c w).nonneg
    (fun u v => (Paths.translates_full X (cutLaw ht e p R c w) (leftEnd ht e)
      (rightEnd ht e z.1) u v).le) hh

end LinearCycles.Pieces
end
