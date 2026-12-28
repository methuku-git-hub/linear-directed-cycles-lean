module

public import LinearCycles.RowCosts

/-! Pass from averaged estimates to one point controlling all arcs.
The parameter space is finite-dimensional, with no bound on its dimension. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open DirectedCycles Finset Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L : Kernel V}

variable {q : Edge X → ℝ}

theorem common_rows (X : Digraph V) [Nonempty (Edge X)]
    (A : (Edge X → ℝ) → Kernel V)
    (hc : ∀ x y, ContinuousOn (fun q => A q x y) (domain (Edge X)))
    {a b : ℝ} (h : ∀ q ∈ domain (Edge X), average X q (A q) ≤ a)
    (hab : a < b) :
    ∃ q ∈ domain (Edge X), ∀ x y, X x y → variation (A q) x y < b := by
  let F (q : Edge X → ℝ) (e : Edge X) := variation (A q) e.val.1 e.val.2
  have hf : ContinuousOn F (domain (Edge X)) := by
    apply continuousOn_pi.mpr
    intro e
    exact continuousOn_finsetSum _ fun z _ => ((hc e.val.1 z).sub (hc e.val.2 z)).abs
  obtain ⟨q,hq,he⟩ := common_point F hf h hab
  exact ⟨q,hq,fun x y hx => he ⟨(x,y),hx⟩⟩

theorem perturb_cost (ht : VertexTransitive X) (hk : Stochastic X K)
    (hl : Stochastic X L) (hq : q ∈ domain (Edge X)) (a : V) :
    average X q K ≤ average X q L + 2 * rowCost K L a a := by
  have he (b : V) : rowCost K L b b = rowCost K L a a := by
    obtain ⟨g,rfl⟩ := ht a b
    exact rowCost_inv hk hl g a a
  have hs (x y : V) : variation K x y ≤ variation L x y + 2 * rowCost K L a a := by
    rw [two_mul,← he x]
    conv_rhs => rhs; rhs; rw [he,← he y]
    rw [variation,variation,rowCost,rowCost,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    linarith [abs_sub_le (K x z) (L x z) (K y z),
      abs_sub_le (L x z) (L y z) (K y z),abs_sub_comm (K y z) (L y z)]
  calc
    _ ≤ ∑ e, q e * (variation L e.val.1 e.val.2 + 2*rowCost K L a a) :=
      sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hs _ _) (hq.1 e)
    _ = _ := by simp only [average,mul_add,sum_add_distrib,← Finset.sum_mul,hq.2,one_mul]

variable {I : Type} [Fintype I]

def blend (w : I → ℝ) (A : I → Kernel V) : Kernel V :=
  fun a b => ∑ i, w i * A i a b

theorem blend_stochastic {w : I → ℝ} {A : I → Kernel V}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (h : ∀ i, Stochastic X (A i)) :
    Stochastic X (blend w A) := by
  refine ⟨fun _ _ => sum_nonneg fun i _ => mul_nonneg (hw i) ((h i).nonneg _ _),?_,?_,?_⟩
  · intro a
    unfold blend
    rw [sum_comm]; simp_rw [← Finset.mul_sum,(h _).row,mul_one]; exact hs
  · intro b
    unfold blend
    rw [sum_comm]; simp_rw [← Finset.mul_sum,(h _).col,mul_one]; exact hs
  intro g a b
  exact sum_congr rfl fun i _ => congrArg (w i * ·) ((h i).inv _ _ _)

theorem blend_cost {w : I → ℝ} (A : I → Kernel V)
    (hw : ∀ i, 0 ≤ w i) (hq : q ∈ domain (Edge X)) :
    average X q (blend w A) ≤ ∑ i, w i * average X q (A i) := by
  unfold average
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  simp_rw [mul_left_comm (w _) (q e),← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hq.1 e)
  unfold variation blend
  simp_rw [← sum_sub_distrib,← mul_sub,Finset.mul_sum]
  rw [sum_comm (f := fun i z => w i * |A i e.val.1 z - A i e.val.2 z|)]
  refine sum_le_sum fun z _ => ?_
  simpa only [abs_mul,abs_of_nonneg (hw _)] using abs_sum_le_sum_abs
    (fun i => w i * (A i e.val.1 z - A i e.val.2 z)) univ

end LinearCycles.Kernel
end
