module

public import LinearCycles.ReturnWeights

/-! Addition and multiplication of charges on independent constituent records, with the intermediate vertex summed out. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}
variable {Y : Type} {M δ : ℝ}
namespace Returns

variable (P : Paths X K A) (Q : Paths X L B) {f : A → ℝ} {g : B → ℝ}
  {a b : ℝ} (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)

def productCost (f : A → ℝ) (g : B → ℝ) (z : V × A × B) := f z.2.1 * g z.2.2

theorem product_measure (f : A → ℝ) (g : B → ℝ) (u v : V) :
    (P.join Q).measure (productCost f g) u v = conv (P.measure f) (Q.measure g) u v := by
  rw [Paths.measure,Fintype.sum_prod_type,conv]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_prod_type,Paths.join,Paths.joinValue,productCost,Paths.measure,
    Finset.sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem measure_add (f g : A → ℝ) (u v : V) :
    P.measure (fun z => f z + g z) u v = P.measure f u v + P.measure g u v := by
  simp only [Paths.measure,mul_add,sum_add_distrib]

theorem row_add (f g : A → ℝ) (u : V) :
    row (P.measure (fun z => f z + g z)) u = row (P.measure f) u + row (P.measure g) u := by
  simp only [row,measure_add,sum_add_distrib]

theorem col_add (f g : A → ℝ) (v : V) :
    col (P.measure (fun z => f z + g z)) v = col (P.measure f) v + col (P.measure g) v := by
  simp only [col,measure_add,sum_add_distrib]

theorem bill_add (f g : A → ℝ) :
    P.bill (fun z => f z + g z) = P.bill f + P.bill g := by
  simp only [Paths.bill,measure_add,sum_add_distrib]

theorem product_row (f : A → ℝ) (g : B → ℝ) (u : V) :
    row ((P.join Q).measure (productCost f g)) u =
      ∑ y, P.measure f u y * row (Q.measure g) y := by
  simp only [row,product_measure,conv,Finset.mul_sum]
  rw [sum_comm]

theorem product_col (f : A → ℝ) (g : B → ℝ) (v : V) :
    col ((P.join Q).measure (productCost f g)) v =
      ∑ y, col (P.measure f) y * Q.measure g y v := by
  simp only [col,product_measure,conv,Finset.sum_mul]
  rw [sum_comm]

theorem product_bill (f : A → ℝ) (g : B → ℝ) :
    (P.join Q).bill (productCost f g) =
      ∑ y, col (P.measure f) y * row (Q.measure g) y := by
  change ∑ u, row ((P.join Q).measure (productCost f g)) u = _
  simp_rw [product_row]
  rw [sum_comm]
  simp only [col,Finset.sum_mul]

end Returns
end LinearCycles.Sampling
end
