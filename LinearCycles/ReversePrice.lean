module

public import LinearCycles.ExteriorScore
public import LinearCycles.ListSample

/-! Averaging the endpoint density backwards over the starting vertex of a retained suffix. This uses the column sums of the retained transition kernel. -/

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

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.reverse_price (hj : j < R) (W : Finset (List (Letters X p)))
    (hw : ∀ z ∈ W, z.length = j) (P : Law V) :
    let D := model ht e p w
    ∑ v, ∑ z ∈ W, D.wordProb z * P.mass (shift ht e v • endpoint ht e z) ≤ 1 := by
  let D := model ht e p w
  let K := tailKernel ht e p w j
  refine le_trans (b := ∑ v, ∑ b, K v b * P.mass b) (sum_le_sum fun v _ => ?_) ?_
  · have hh := D.word_sum (F := fun z => P.mass (shift ht e v • endpoint ht e z))
      W hw (fun _ => P.nonneg _)
    rw [kept_endpoint,shift_eq] at hh
    exact hh
  rw [sum_comm]
  simp only [← sum_mul,show ∀ b, (∑ v, K v b) = 1 from (s.tail_st hj).col,one_mul,P.norm,le_refl]

theorem Selected.forward_price (hi : i < R) (W : Finset (List (Letters X p)))
    (hw : ∀ x ∈ W, x.length = i) :
    ∑ x ∈ W, (model ht e p w).wordProb x ≤ 1 := by
  let D := model ht e p w
  have hh := D.word_sum (F := fun _ => 1) W hw (fun _ => zero_le_one)
  simpa only [mul_one,D.kept_const (s.advance.1 _ hi).1] using hh

end LinearCycles.Pieces
end
