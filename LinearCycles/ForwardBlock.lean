module

public import LinearCycles.ForwardPrice

/-! A forward block estimate, using the ratio of the long and short endpoint laws at the common anchor. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Info Model Tests
variable (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
variable {t k m n : ℕ} {f : ℕ → Observation V → ℝ} {x y : List (Letters X p)}

theorem forward_inner (g : Aut X) (hf : ForwardTest (lazyStep X w) t f)
    (hx : x.length = t) (hy : y.length = k) (m : ℕ) :
    let D := model ht e p w
    avg D.law m (fun z => weight D.test (x++y++z) * price ht e p w t k (x++y++z) *
      throughWord ht e p g f t (x++y++z)) ≤
      weight D.test y * (future ht e p w g f t k m x ((g*frame ht e x) • endpoint ht e y) /
        D.saved k (D.last y)) := by
  let D := model ht e p w
  let v := (g*frame ht e x) • endpoint ht e y
  let P := D.transition ht e (t+k) (g • e) v / D.saved k (D.last y)
  have h : t ≤ (x++y).length := by simp [hx]
  refine le_trans (b := avg D.law m (fun z => weight D.test y * P *
    (weight D.test z * throughWord ht e p g f t (x++y++z)))) ?_ ?_
  · apply avg_mono
    intro z _
    have hh := (D.append_upper (x++y) z).trans
      (mul_le_mul_of_nonneg_right (drop_prefix ht e p w x y) (weight_mem D.test_unit _).1)
    have he : price ht e p w t k (x++y++z) = P := price_app ht e p w g hx hy z
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (price_nn ht e p w t k _)) (product_nn ht e g _ f (fun i hi => (hf i hi).1) 0 _)).trans_eq ?_
    rw [he]; unfold throughWord D; ring
  rw [avg_scale,suffix_product ht e p w g h]
  simp_rw [product_pre ht e g _ f hx.ge y,endpoint_append]
  unfold future P v
  simp only [mul_smul]
  exact le_of_eq (by ring)

theorem forward_block (hw : w ∈ domain (Edge X)) (hf : ForwardTest (lazyStep X w) t f)
    (hp : 0 < (model ht e p w).sigma (t+k)) (m : ℕ) :
    let D := model ht e p w
    avg D.law (t+k+m) (insertTest D.test
      (fun x => price ht e p w t k x * productMean ht e p f t x)) ≤ D.sigma k * D.sigma m := by
  let D := model ht e p w
  let Q := flat (Aut X)
  change avg D.law (t+k+m) (fun x =>
    weight D.test x * (price ht e p w t k x * productMean ht e p f t x)) ≤ D.sigma k * D.sigma m
  simp_rw [← mul_assoc]
  rw [avg_frames,← Q.mean_const (D.sigma k * D.sigma m)]
  apply Law.mono
  intro g
  rw [avg_append,avg_append]
  have hh := mul_le_mul_of_nonneg_left (future_mean ht e p w hw g hf hp m)
    (show 0 ≤ D.sigma k from total_nonneg _ D.test_unit k)
  refine le_trans ?_ hh
  rw [← avg_scale]
  apply avg_mono
  intro x hx
  refine le_trans ?_ (cancel_avg ht e p w (g*frame ht e x) k
    (future ht e p w g f t k m x) (future_nn ht e p w g hf k m x))
  exact avg_mono _ fun y hy => forward_inner ht e p w g hf hx hy m

end LinearCycles.Pieces
end
