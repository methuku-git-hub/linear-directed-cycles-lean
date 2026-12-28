module

public import LinearCycles.BlockProducts

/-! The price for shortening a retained interval in a forward test. The endpoint probability in the denominator cancels in the average over the shorter part. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Info Model Tests
variable (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
variable {t k m n : ℕ} {f : ℕ → Observation V → ℝ} {x y : List (Letters X p)}

def price (t k : ℕ) (x : List (Letters X p)) :=
  let D := model ht e p w
  D.saved (t+k) (D.last (x.take (t+k))) / D.saved k (D.last (part x t (t+k)))

theorem price_nn (t k : ℕ) (x : List (Letters X p)) :
    0 ≤ price ht e p w t k x := by
  let D := model ht e p w
  have hh (n : ℕ) (z : V) : 0 ≤ D.saved n z :=
    div_nonneg (D.entry_nonneg _ _) (total_nonneg D.law D.test_unit _)
  exact div_nonneg (hh _ _) (hh _ _)

theorem price_app (g : Aut X) (hx : x.length = t) (hy : y.length = k)
    (z : List (Letters X p)) :
    let D := model ht e p w
    price ht e p w t k (x++y++z) =
      D.transition ht e (t+k) (g • e) ((g * frame ht e x) • endpoint ht e y) /
        D.saved k (D.last y) := by
  let D := model ht e p w
  have hh : (x++y++z).take (t+k) = x++y := by
    rw [show t+k=(x++y).length by simp [hx,hy],List.take_left]
  have hj : part (x++y++z) t (t+k) = y := by
    rw [part,hh,← hx,List.drop_left]
  change D.saved (t+k) (D.last ((x++y++z).take (t+k))) / D.saved k (D.last (part (x++y++z) t (t+k))) = D.transition ht e (t+k) (g • e) ((g * frame ht e x) • endpoint ht e y) / D.saved k (D.last y)
  rw [hj,hh,mul_smul,← endpoint_append,D.saved_at ht (framed ht e p w)]
  rfl

def future (g : Aut X) (f : ℕ → Observation V → ℝ) (t k m : ℕ)
    (x : List (Letters X p)) (v : V) :=
  let D := model ht e p w
  D.transition ht e (t+k) (g • e) v *
    ∑ z, productAt ht e g z f 0 t x * D.moveRow ht e m v z

theorem future_nn (g : Aut X) (hf : ForwardTest (lazyStep X w) t f)
    (k m : ℕ) (x : List (Letters X p)) (v : V) : 0 ≤ future ht e p w g f t k m x v :=
  let D := model ht e p w
  mul_nonneg (div_nonneg (D.entry_nonneg _ _) (total_nonneg _ D.test_unit _))
    (sum_nonneg fun _ _ => mul_nonneg
      (product_nn ht e g _ f (fun i hi => (hf i hi).1) 0 _) (D.entry_nonneg _ _))

theorem future_mean (hw : w ∈ domain (Edge X)) (g : Aut X) (hf : ForwardTest (lazyStep X w) t f)
    (hp : 0 < (model ht e p w).sigma (t+k)) (m : ℕ) :
    let D := model ht e p w
    avg D.law t (fun x => ∑ v, future ht e p w g f t k m x v) ≤ D.sigma m := by
  let D := model ht e p w
  have hh := D.transition_st ht (framed ht e p w) hp
  change avg D.law t (fun x => ∑ v, future ht e p w g f t k m x v) ≤ D.sigma m
  rw [avg_sum _ _ univ (fun v x => future ht e p w g f t k m x v)]
  calc
    _ ≤ ∑ v, D.transition ht e (t+k) (g • e) v * D.sigma m := by
      refine sum_le_sum fun v _ => ?_
      unfold future
      rw [avg_scale]
      refine mul_le_mul_of_nonneg_left ?_ (hh.nonneg _ _)
      rw [avg_sum _ _ univ (fun z x => productAt ht e g z f 0 t x * D.moveRow ht e m v z)]
      refine le_trans (b := ∑ z, D.moveRow ht e m v z) (sum_le_sum fun z _ => ?_) ?_
      · rw [avg_scale_right]
        exact mul_le_of_le_one_left (D.entry_nonneg _ _)
          (raw_forward ht e p.radius p.tags hw g z hf)
      · exact le_of_eq ((Fintype.sum_equiv ((shift ht e v)⁻¹ : automorphismGroup X).val _
          (D.entry m) (fun _ => rfl)).trans (D.entry_sum _))
    _ = _ := by rw [← sum_mul,hh.row,one_mul]

end LinearCycles.Pieces
end
