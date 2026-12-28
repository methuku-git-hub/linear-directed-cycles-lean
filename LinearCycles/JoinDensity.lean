module

public import LinearCycles.TwoSeams

/-! When crossing tests do not decrease the weight, the mass of a failed test after splicing is controlled by its reference prediction at the given future. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model
variable (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ) (H : p.sizes)
variable {a s : ℕ} {x y z : List (Letters X p)} {F : List (Letters X p) → ℝ}

def intact (x z y : List (Letters X p)) :=
  let D := model ht e p w
  weight D.test x * weight D.test z * weight D.test y ≤ strict D.test (joinedWord H x z ++ y)

def afterJoin (F : List (Letters X p) → ℝ) (x z y : List (Letters X p)) :=
  if intact ht e p w H x z y then F (joinedWord H x z ++ y) else 0

theorem join_point (hF : ∀ x, 0 ≤ F x) (x z y : List (Letters X p)) :
    let D := model ht e p w
    weight D.test x * (weight D.test z * afterJoin ht e p w H F x z y) * weight D.test y ≤
      strict D.test (joinedWord H x z ++ y) * F (joinedWord H x z ++ y) := by
  let D := model ht e p w
  unfold afterJoin
  split
  next h =>
    unfold intact at h
    dsimp only at h
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h (hF (joinedWord H x z ++ y)))
  simp only [mul_zero,zero_mul]
  exact mul_nonneg (strict_mem D.test_unit _).1 (hF _)

theorem join_density (hp : 0 < H.val) (hF : ∀ x, 0 ≤ F x)
    (ha : 0 < (model ht e p w).sigma (a+s)) (hy : 0 < weight (model ht e p w).test y) :
    let D := model ht e p w
    avg D.law a (fun x => weight D.test x * avg D.law s (fun z =>
        weight D.test z * afterJoin ht e p w H F x z y)) ≤
      D.sigma a * D.sigma s * ((joinCost p H)^2 * D.prediction (a+s) F y) := by
  let D := model ht e p w
  let J := joinCost p H
  have hh := two_seams ht e p w H hp a s (fun r => strict D.test (r++y) * F (r++y))
    (fun r => mul_nonneg (strict_mem D.test_unit _).1 (hF _))
  have hv : D.sigma (a+s) ≤ D.sigma a * D.sigma s := by
    simpa only [sigma,Nat.add_sub_cancel_left] using total_upper D.law D.test_unit
      (by omega : a ≤ a+s)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv
    (mul_nonneg (sq_nonneg _) (D.prediction_nonneg _ hF _)))
  apply le_of_mul_le_mul_right _ hy
  refine le_trans ?_ (hh.trans_eq ?_)
  · rw [← avg_scale_right]
    apply avg_mono
    intro x _
    rw [← avg_scale,← avg_scale_right]
    exact avg_mono _ fun z _ => join_point ht e p w H hF x z y
  change J^2 * D.pastTest (a+s) F y = D.sigma (a+s) * (J^2 *
    (D.pastTest (a+s) F y / (D.sigma (a+s)*weight D.test y))) * weight D.test y
  have hs : 0 < D.sigma (a+s) := ha
  have hw : 0 < weight D.test y := hy
  field_simp

end LinearCycles.Pieces
end
