module

public import LinearCycles.BlockProducts

/-! For a reverse test the column sum pays for the entire remaining suffix. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Info Model Tests
variable (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
variable {t k m n : ℕ} {f : ℕ → Observation V → ℝ} {x y : List (Letters X p)}

theorem reverse_block (hw : w ∈ domain (Edge X)) (hf : ReverseTest (lazyStep X w) t f) (m : ℕ) :
    let D := model ht e p w
    avg D.law (t+m) (insertTest D.test (productMean ht e p f t)) ≤ D.sigma m := by
  let D := model ht e p w
  let Q := flat (Aut X)
  let H := fun (g : Aut X) z (x : List (Letters X p)) =>
    productAt ht e g z f 0 t x * D.moveRow ht e m (g • endpoint ht e x) z
  change avg D.law (t+m) (fun x => weight D.test x * productMean ht e p f t x) ≤ D.sigma m
  rw [avg_frames]
  refine le_trans (b := Q.mean (fun g => ∑ z, avg D.law t (H g z))) ?_ ?_
  · apply Law.mono
    intro g
    rw [avg_append,← avg_sum]
    apply avg_mono
    intro x hx
    refine le_trans ?_ (suffix_product ht e p w (f := f) g hx.ge m).le
    exact avg_mono _ fun y _ => mul_le_mul_of_nonneg_right (drop_prefix ht e p w x y)
      (product_nn ht e g _ f (fun i hi => (hf i hi).1) 0 _)
  have hc : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e⟩)
  apply le_of_mul_le_mul_left _ hc
  rw [Law.sum,Finset.mul_sum]
  calc
    _ ≤ ∑ _z : V, D.sigma m := by
      refine sum_le_sum fun z _ => ?_
      exact (raw_reverse ht e p.radius p.tags hw z (fun v => D.moveRow ht e m v z)
        (fun _ => D.entry_nonneg _ _) hf).trans_eq ((framed ht e p w).col ht m z)
    _ = _ := by simp

end LinearCycles.Pieces
end
