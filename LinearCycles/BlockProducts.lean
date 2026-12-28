module

public import LinearCycles.EndpointAverage

/-! Products observed along an isolated block, translated by a uniform automorphism. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Info Model Tests
variable (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
variable {t k m n : ℕ} {f : ℕ → Observation V → ℝ} {x y : List (Letters X p)}

def throughWord (g : Aut X) (f : ℕ → Observation V → ℝ) (t : ℕ) (x : List (Letters X p)) :=
  productAt ht e g (g • endpoint ht e x) f 0 t x

def productMean (f : ℕ → Observation V → ℝ) (t : ℕ) (x : List (Letters X p)) :=
  (flat (Aut X)).mean (fun g => throughWord ht e p g f t x)

theorem productMean_nn (hf : ∀ i < t, ∀ a, 0 ≤ f i a) (x : List (Letters X p)) :
    0 ≤ productMean ht e p f t x :=
  (flat (Aut X)).ge_zero fun g => product_nn ht e g _ f hf 0 x

theorem avg_frames (H : List (Letters X p) → ℝ) (f : ℕ → Observation V → ℝ) (t n : ℕ) :
    avg (model ht e p w).law n (fun x => H x * productMean ht e p f t x) =
    (flat (Aut X)).mean fun g => avg (model ht e p w).law n fun x =>
      H x * throughWord ht e p g f t x := by
  rw [exchange_avg]
  simp only [Law.scale,productMean]

theorem drop_prefix (x y : List (Letters X p)) :
    let D := model ht e p w
    weight D.test (x++y) ≤ weight D.test y :=
  let D := model ht e p w
  (D.append_upper _ _).trans
    (mul_le_of_le_one_left (weight_mem D.test_unit _).1 (weight_mem D.test_unit _).2)

theorem suffix_product (g : Aut X) (hx : t ≤ x.length) (m : ℕ) :
    let D := model ht e p w
    avg D.law m (fun y => weight D.test y * throughWord ht e p g f t (x++y)) =
      ∑ z, productAt ht e g z f 0 t x * D.moveRow ht e m (g • endpoint ht e x) z := by
  let D := model ht e p w
  let F := fun z => productAt ht e g z f 0 t x
  refine Eq.trans (avg_congr _ (g := fun y => weight D.test y *
    F ((g * frame ht e x) • endpoint ht e y)) fun y _ => ?_) ?_
  · unfold throughWord F
    rw [product_pre ht e _ _ _ hx,endpoint_append,mul_smul]
  rw [moved_avg,mul_smul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end LinearCycles.Pieces
end
