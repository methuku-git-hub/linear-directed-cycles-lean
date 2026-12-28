module

public import LinearCycles.FinalMark
public import LinearCycles.TaxedTest

/-! Pointwise upper bound when one specifies the endpoint of a retained word, its internal tax, and the tag at its right boundary. -/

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

def insideCost (x : List (Letters X p)) :=
  ∑ i ∈ range (x.length-1), atTag (mark (p := p)) x i

theorem inside_eq (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (x : List (Letters X p)) :
    (insideCost x : ℝ) = (model ht e p w).tax x := by
  change _ = taxSum (mark (p := p)) x
  simp only [taxSum,insideCost,Nat.cast_sum]

omit [Fintype V] in
theorem inside_free : FreeTag (insideCost (X := X) (p := p)) := by
  intro x a t u
  have hh := free_tax (mark (p := p) (X := X)) x a t u
  apply Nat.cast_injective (R := ℝ)
  simpa only [insideCost,Nat.cast_sum,taxSum] using hh

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.hidden_price (hk : 0 < k) (hl : k < R)
    (g : Aut X) (v : V) (b : Option p.sizes) (m : ℕ) :
    (model ht e p w).keptAvg k (fun y =>
      if lastMark y = b then
        if g • endpoint ht e y = v ∧ insideCost y = m then 1 else 0
      else 0) ≤ p.tags.mass b * (2 * exp ((m:ℝ) - p.score k)) := by
  let D := model ht e p w
  let F := fun y : List (Letters X p) =>
    if g • endpoint ht e y = v ∧ insideCost y = m then (1:ℝ) else 0
  have hf : FreeTag F := by
    intro x a t u
    simp only [F,free_endpoint ht e x a t u,inside_free x a t u]
  rw [final_mark_kept ht e w hf b hk]
  refine mul_le_mul_of_nonneg_left ?_ (p.tags.nonneg _)
  let f := fun u : V => if u = v then (1:ℝ) else 0
  have he := s.taxed_test hk hl g f (by intro z; unfold f; split <;> norm_num)
  rw [show ∑ u, f u = 1 by simp [f],mul_one] at he
  have hh := mul_le_mul_of_nonneg_left he (exp_pos (m:ℝ)).le
  rw [← D.kept_scale, mul_left_comm _ 2,← exp_add,← sub_eq_add_neg] at hh
  refine le_trans (D.kept_mono ?_) hh
  intro y _
  dsimp only [F,f]
  split
  next hv =>
    have hc : D.tax y = m := (inside_eq ht e w y).symm.trans (by rw [hv.2])
    rw [ite_eq_left hv.1,hc,mul_one,← exp_add,add_neg_cancel,exp_zero]
  split <;> positivity

end LinearCycles.Pieces
end
