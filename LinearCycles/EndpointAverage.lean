module

public import LinearCycles.RawMoments

/-! Evaluate a weighted test of the endpoint by transporting the initial
row. The starting frame may depend on all earlier letters. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Info
variable {ht : VertexTransitive X} {x y : List (Letter X T)} {i k m n : ℕ}
    {f : ℕ → Observation V → ℝ} {P : Law T}
open Model
variable {p : Plan}
variable (ht : VertexTransitive X) (e : V) (p : Plan) (q : Edge X → ℝ)

theorem moved_avg (g : Aut X) (n : ℕ) (F : V → ℝ) :
    let D := model ht e p q
    avg D.law n (fun y => weight D.test y * F (g • endpoint ht e y)) =
      ∑ v, D.moveRow ht e n (g • e) v * F v := by
  let D := model ht e p q
  have he (y : List (Letters X p)) : weight D.test y * F (g • endpoint ht e y) =
      ∑ v, atEnd D.last (weight D.test) v y * F (g • v) := by
    simp only [atEnd,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    rfl
  change avg D.law n (fun y => weight D.test y * F (g • endpoint ht e y)) =
    ∑ v, D.moveRow ht e n (g • e) v * F v
  simp_rw [he]
  rw [avg_sum D.law n univ (fun v y => atEnd D.last (weight D.test) v y * F (g • v))]
  refine Fintype.sum_equiv g.val _ _ fun v => ?_
  change _ = D.moveRow ht e n (g • e) (g • v) * F (g • v)
  rw [(framed ht e p q).move_row ht,avg_scale_right]
  rfl

theorem cancel_avg (g : Aut X) (n : ℕ) (F : V → ℝ) (hf : ∀ v, 0 ≤ F v) :
    let D := model ht e p q
    avg D.law n (fun y => weight D.test y *
      (F (g • endpoint ht e y) / D.saved n (D.last y))) ≤ D.sigma n * ∑ v, F v := by
  let D := model ht e p q
  let G := fun v => F v / D.transition ht e n (g • e) v
  have he (y : List (Letters X p)) : F (g • endpoint ht e y) / D.saved n (D.last y) =
      G (g • endpoint ht e y) := by
    rw [show D.last y = endpoint ht e y from rfl,show G (g • endpoint ht e y) =
      F (g • endpoint ht e y) / D.transition ht e n (g • e) (g • endpoint ht e y) from rfl,
      D.saved_at ht (framed ht e p q)]
  change avg D.law n (fun y => weight D.test y *
    (F (g • endpoint ht e y) / D.saved n (D.last y))) ≤ D.sigma n * ∑ v, F v
  simp_rw [he]
  rw [moved_avg,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  let a := D.moveRow ht e n (g • e) v
  have hn : 0 ≤ D.sigma n := total_nonneg _ D.test_unit n
  change a * (F v / (a / D.sigma n)) ≤ D.sigma n * F v
  by_cases ha : a = 0
  · rw [ha,zero_mul]
    exact mul_nonneg hn (hf _)
  rw [div_div_eq_mul_div,mul_div_cancel₀ _ ha,mul_comm]

end LinearCycles.Pieces
end
