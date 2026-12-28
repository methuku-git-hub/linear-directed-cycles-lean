module

public import LinearCycles.ExtensionData
public import LinearCycles.ClassSelection

/-! Cost of an inward extension at one boundary. On the right retain the probabilities of both boundary tags until averaging over reverse extensions. -/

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

def expansion (p : Plan) (k m : ℕ) :=
  2 * exp (p.score k - p.score (k-m) + curved m/100)

theorem exp_growth (p : Plan) (k m : ℕ) {a b : ℕ} {r : ℝ}
    (hr : (b:ℝ) + r ≤ a) (ha : a' ≤ curved m/100) :
    2 * exp ((b:ℝ)-p.score (k-m)) * exp a' ≤
      exp ((a:ℝ)-p.score k) * (expansion p k m * exp (-r)) := by
  unfold expansion
  rw [mul_assoc,← exp_add,mul_assoc 2,← exp_add,mul_left_comm _ 2,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.left_price (hg : LeftGrowth E E' y) (hl : E'.left.length < R)
    (k : ℕ) (ha : a' ≤ curved m/100) :
    let D := model ht e p w
    E'.price ht e w (k-m) * exp a' ≤
      E.price ht e w k * (expansion p k m * (D.wordProb y * exp (-D.tax y))) := by
  let D := model ht e p w
  rw [hg.left,List.length_append] at hl
  have hh := D.word_append s.advance.1 s.plan.bounds.small hl
  have hu : (E'.cost:ℝ) + D.tax y ≤ E.cost := by
    rw [hg.cost,Nat.cast_add,Nat.cast_add,inside_eq ht e w]
    dsimp [D]
    linarith [Nat.cast_nonneg (α := ℝ) (sizeOfMark (lastMark y))]
  have hc := exp_growth p k m hu ha
  let f := D.wordProb E.left * D.wordProb E.right * p.tags.mass E.seam * D.wordProb y
  have hf : 0 ≤ f := mul_nonneg (mul_nonneg (mul_nonneg (D.word_nn _) (D.word_nn _))
    (p.tags.nonneg _)) (D.word_nn _)
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (D.word_nn E.right))
      (p.tags.nonneg E.seam)) (exp_pos ((E'.cost:ℝ)-p.score (k-m))).le) (exp_pos a').le
  simp only [Outside.price,hg.left,hg.right,hg.seam]
  refine he.trans ?_
  have h₀ := mul_le_mul_of_nonneg_left hc hf
  dsimp only [f,D] at h₀ ⊢
  linarith only [h₀]

theorem Selected.right_price (hg : RightGrowth ht e E E' y) (hl : E'.right.length < R)
    (k : ℕ) (ha : a' ≤ curved m/100) :
    let D := model ht e p w
    E'.price ht e w (k-m) * exp a' * p.tags.mass E.seam ≤
      E.price ht e w k * (expansion p k m * (p.tags.mass E'.seam * (D.wordProb y * exp (-D.tax y)))) := by
  let D := model ht e p w
  obtain ⟨z,hz,hr⟩ := hg.right
  rw [hz,List.length_append] at hl
  have hh := D.word_append s.advance.1 s.plan.bounds.small hl
  have hp : D.wordProb z = D.wordProb E.right := by
    rw [← hr]
    exact (aligned_prob ht e _ w z).symm
  rw [hp] at hh
  have hu : (E'.cost:ℝ) + D.tax y ≤ E.cost := by
    rw [hg.cost,Nat.cast_add,Nat.cast_add,inside_eq ht e w]
    dsimp [D]
    linarith [Nat.cast_nonneg (α := ℝ) (sizeOfMark E'.seam)]
  have hc := exp_growth p k m hu ha
  let f := D.wordProb E.left * D.wordProb E.right * p.tags.mass E.seam *
    p.tags.mass E'.seam * D.wordProb y
  have hf : 0 ≤ f := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (D.word_nn _) (D.word_nn _)) (p.tags.nonneg _)) (p.tags.nonneg _)) (D.word_nn _)
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (D.word_nn E.left))
      (p.tags.nonneg E'.seam)) (exp_pos ((E'.cost:ℝ)-p.score (k-m))).le) (exp_pos a').le)
    (p.tags.nonneg E.seam)
  simp only [Outside.price,hg.left,hz]
  refine he.trans ?_
  have h₀ := mul_le_mul_of_nonneg_left hc hf
  dsimp only [f,D] at h₀ ⊢
  linarith only [h₀]

end LinearCycles.Pieces
end
