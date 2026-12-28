module

public import LinearCycles.LeftClass

/-! Weight a stretch read backwards from its given endpoint. The new boundary tag sums out, and the old one contributes exactly its original probability. -/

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

variable (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)

def rightTest (v : V) (G : V → List (Letters X p) → ℝ) (b : V) (y : List (Letters X p)) :=
  if shift ht e b • endpoint ht e y = v then exp (-(model ht e p w).tax y) * G b y else 0

def backRead (v : V) (m : ℕ) (G : V → List (Letters X p) → ℝ) :=
  ∑ b, (model ht e p w).keptAvg m (rightTest ht e w v G b)

def rightCharge (v : V) (z₀ : Option p.sizes) (G : V → List (Letters X p) → ℝ)
    (a : Option p.sizes × V × List (Letters X p)) :=
  p.tags.mass a.1 * ((model ht e p w).wordProb a.2.2 *
    (if lastMark a.2.2 = z₀ then rightTest ht e w v G a.2.1 a.2.2 else 0))

theorem rightTest_nonneg (hg : ∀ b y, 0 ≤ G b y) (b : V) (y : List (Letters X p)) :
    0 ≤ rightTest ht e w v G b y := by
  unfold rightTest
  split
  · exact mul_nonneg (exp_pos _).le (hg _ _)
  exact le_rfl

theorem rightCharge_nonneg (hg : ∀ b y, 0 ≤ G b y) (a : Option p.sizes × V × List (Letters X p)) :
    0 ≤ rightCharge ht e w v z₀ G a := by
  refine mul_nonneg (p.tags.nonneg _) (mul_nonneg ((model ht e p w).word_nn _) ?_)
  split
  · exact rightTest_nonneg _ _ _ hg _ _
  exact le_rfl

theorem rightTest_free (hf : ∀ b, FreeTag (G b)) (v b : V) : FreeTag (rightTest ht e w v G b) := by
  intro x a t u
  have he : FreeTag (model ht e p w).tax := free_tax (mark (p := p) (X := X))
  simp only [rightTest,free_endpoint ht e x a t u,he x a t u,hf b x a t u]

theorem right_charge_sum (hg : ∀ b y, 0 ≤ G b y) (hf : ∀ b, FreeTag (G b))
    (hm : 0 < m) (W : Finset (List (Letters X p))) (hw : ∀ y ∈ W, y.length = m)
    (v : V) (z₀ : Option p.sizes) :
    ∑ a ∈ ((univ : Finset (Option p.sizes)) ×ˢ (univ : Finset V) ×ˢ W), rightCharge ht e w v z₀ G a ≤
      p.tags.mass z₀ * backRead ht e w v m G := by
  let D := model ht e p w
  simp only [sum_product,rightCharge,← Finset.mul_sum,← Finset.sum_mul,p.tags.norm,one_mul]
  rw [backRead,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  have hh := D.word_sum (F := fun y => if lastMark y = z₀ then rightTest ht e w v G b y else 0)
    W hw (by
      intro y
      split
      · exact rightTest_nonneg _ _ _ hg _ _
      exact le_rfl)
  exact hh.trans_eq (final_mark_kept ht e w (rightTest_free _ _ _ hf v b) z₀ hm)

end LinearCycles.Pieces
end
