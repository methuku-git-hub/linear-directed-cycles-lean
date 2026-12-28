module

public import LinearCycles.OutsideData

/-! Each specified exterior has terminal mass at most a polynomial multiple of its reference price. -/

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

theorem outside_right (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (hj : E.right.length = j)
    (x y : List (Letters X p)) :
    let D := model ht e p w
    D.keptAvg j (fun z => if outsideData ht e x y z = E then 1 else 0) =
      if x = E.left then
        (if lastMark y = E.seam then
          if frame ht e x • endpoint ht e y = E.base ∧ insideCost y = E.cost then (1:ℝ) else 0
        else 0) * D.wordProb E.right
      else 0 := by
  let D := model ht e p w
  simp only [outside_eq]
  by_cases hx : x = E.left
  · by_cases hy : lastMark y = E.seam
    · by_cases hz : frame ht e x • endpoint ht e y = E.base ∧ insideCost y = E.cost
      · rw [hx] at hz
        simp only [hx,hy,hz.1,hz.2,true_and,ite_true,one_mul]
        rw [aligned_mean ht e (frame ht e (E.left++y)) w j
          (fun z => if z = E.right then (1:ℝ) else 0),wordProb,hj]
        apply D.kept_congr
        intro z _
        by_cases hu : z = E.right <;> simp [hu]
      simp only [hx,hy,true_and,ite_true]
      rw [hx] at hz
      simp only [hz,false_and,ite_false,zero_mul,kept_zero]
    simp only [hx,hy,true_and,false_and,ite_false,ite_true,zero_mul,kept_zero]
  simp only [hx,false_and,ite_false,kept_zero]

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.outside_middle (hi : E.left.length = i) (hj : E.right.length = j)
    (hk : 0 < k) (hl : k < R) :
    let D := model ht e p w
    (D.keptAvg i fun x => D.keptAvg k fun y => D.keptAvg j fun z =>
      if outsideData ht e x y z = E then 1 else 0) ≤ 2 * E.price ht e w k := by
  let D := model ht e p w
  let M := fun _ : List (Letters X p) => p.tags.mass E.seam * (2 * exp ((E.cost:ℝ) - p.score k)) * D.wordProb E.right
  have hn : 0 ≤ D.wordProb E.right := D.word_nn _
  refine le_trans (b := D.keptAvg i (fun x => if x = E.left then M x else 0)) ?_ ?_
  · apply D.kept_mono
    intro x _
    simp only [outside_right ht e w hj]
    by_cases he : x = E.left
    · simp only [he,ite_true,kept_right]
      exact mul_le_mul_of_nonneg_right
        (s.hidden_price hk hl (frame ht e E.left) E.base E.seam E.cost) hn
    simp only [he,ite_false,kept_zero,le_refl]
  have he : D.keptAvg i (fun x => if x = E.left then M x else 0) = D.wordProb E.left * M E.left := by
    refine Eq.trans (D.kept_congr ?_) (D.kept_at_fn hi M)
    intro z _
    by_cases hu : z = E.left <;> simp [hu]
  rw [he]
  unfold Outside.price M
  dsimp only [D]
  exact le_of_eq (by ring)

theorem Selected.outside_price (h : i+k+j = R) (hi : 0 < i) (hk : 0 < k)
    (hl : E.left.length = i) (hr : E.right.length = j) :
    ((model ht e p w).terminalLaw R).prob (fun x => exterior ht e i j (List.ofFn x) = E) ≤
      16*(R:ℝ)^C * E.price ht e w k := by
  let D := model ht e p w
  refine (s.three_bound h hi hk (F := fun l => if exterior ht e i j l = E then 1 else 0)
    (by intro l; split <;> norm_num)).trans ?_
  rw [show 16*(R:ℝ)^C * E.price ht e w k = 8*(R:ℝ)^C * (2*E.price ht e w k) by ring]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (s.outside_middle hl hr hk (by omega))) (by positivity)
  refine D.kept_mono fun x hx => D.kept_mono fun y _ => D.kept_mono fun z hz => ?_
  rw [outside_append ht e hx hz]

end LinearCycles.Pieces
end
