module

public import LinearCycles.OrbitLaw

/-! Two comparisons around the lazy step suffice for smoothness
averaged over the chosen orbit law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open DirectedCycles Finset Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L : Kernel V}

variable {q : Edge X → ℝ}

def rowCost (K L : Kernel V) (a b : V) := ∑ y, |K a y - L b y|

def average (X : Digraph V) (q : Edge X → ℝ) (K : Kernel V) :=
  ∑ e, q e * variation K e.val.1 e.val.2

theorem rowCost_inv (hk : Stochastic X K) (hl : Stochastic X L) :
    Sym X (rowCost K L) := by
  intro g a b
  symm
  exact Fintype.sum_equiv g.toEquiv _ _ (fun z => by rw [hk.inv,hl.inv])

theorem compare_rows (K L : Kernel V) (a b : V) :
    variation K a b ≤ rowCost K L a b + rowCost K L b b := by
  rw [rowCost,rowCost,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  exact (abs_sub_le (K a y) (L b y) (K b y)).trans_eq
    (by rw [abs_sub_comm (L b y) (K b y)])

theorem follow_cost (ht : VertexTransitive X) (hk : Stochastic X K)
    (q : Edge X → ℝ) (a : V) :
    (∑ b, follow X q a b * variation K a b) = average X q K := by
  unfold follow average
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  calc
    _ = ∑ b, q e * distribute e a b * variation K e.val.1 e.val.2 := by
      refine sum_congr rfl fun b _ => ?_
      by_cases h : orbit e a b
      · obtain ⟨g,rfl,rfl⟩ := h
        have he := rowCost_inv hk hk (⟨g.val,g.property⟩ : Automorphism X) e.val.1 e.val.2
        exact congrArg (_ * ·) he
      simp [distribute,h]
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum,(distribute_stochastic ht e).row,mul_one]

theorem avg_smooth (ht : VertexTransitive X) (hk : Stochastic X K)
    (hl : Stochastic X L) (hq : q ∈ domain (Edge X)) (a : V) :
    average X q K ≤ 2 * ∑ b, lazyStep X q a b * rowCost K L a b := by
  have he (b : V) : rowCost K L b b = rowCost K L a a := by
    obtain ⟨g,rfl⟩ := ht a b
    exact rowCost_inv hk hl g a a
  have hf := follow_stochastic ht hq
  rw [← follow_cost ht hk q a]
  calc
    _ ≤ ∑ b, follow X q a b * (rowCost K L a b + rowCost K L a a) := by
      refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hf.nonneg _ _)
      exact (compare_rows K L a b).trans_eq (by rw [he b])
    _ = _ := by
      simp only [lazyStep,mix,add_div,add_mul,mul_add,sum_add_distrib,
        div_mul_eq_mul_div,← sum_div,← Finset.sum_mul,hf.row,one_mul]
      simp [stay,ite_mul]
      ring

end LinearCycles.Kernel
end
