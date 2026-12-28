module

public import LinearCycles.PathMass
public import LinearCycles.Convolution

/-! Concatenate at an explicitly recorded intermediate point. Independent constituent choices give the product of their original masses. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

namespace Paths
variable (P : Paths X K A) (Q : Paths X L B)

def joinValue (u v : V) (z : V × A × B) :=
  P.value u z.1 z.2.1 * Q.value z.1 v z.2.2

theorem join_sum (u v : V) : ∑ z, P.joinValue Q u v z = conv P.total Q.total u v := by
  simp only [Fintype.sum_prod_type,joinValue,conv,total,← Finset.mul_sum,← Finset.sum_mul]

def join : Paths X (conv K L) (V × A × B) where
  st := conv_stochastic P.st Q.st
  value := P.joinValue Q
  nonneg _ _ _ := mul_nonneg (P.nonneg _ _ _) (Q.nonneg _ _ _)
  cap u v := by
    rw [P.join_sum]
    exact sum_le_sum fun _ _ => mul_le_mul (P.total_le _ _) (Q.total_le _ _)
      (Q.total_nn _ _) (P.st.nonneg _ _)
  invariant g u v := by
    rw [P.join_sum,P.join_sum]
    symm
    exact Fintype.sum_equiv g.toEquiv _ _ fun z => by
      simp only [total,P.invariant g,Q.invariant g]

theorem join_total : (P.join Q).total = conv P.total Q.total :=
  funext fun u => funext fun v => P.join_sum Q u v

def added (f : A → ℝ) (g : B → ℝ) (z : V × A × B) := f z.2.1 + g z.2.2

theorem join_measure (f : A → ℝ) (g : B → ℝ) (u v : V) :
    (P.join Q).measure (added f g) u v =
      conv (P.measure f) Q.total u v + conv P.total (Q.measure g) u v := by
  rw [measure,Fintype.sum_prod_type,conv,conv,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [Fintype.sum_prod_type,join,joinValue,added,measure,total,Finset.sum_mul]
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

end Paths

end LinearCycles.Sampling
end
