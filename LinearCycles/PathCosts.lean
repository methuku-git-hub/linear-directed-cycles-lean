module

public import LinearCycles.PathProduct

/-! Summing over endpoints, both the failed mass and any nonnegative additive charge are subadditive under concatenation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

theorem right_contraction (h : ∀ u v, 0 ≤ K u v) (hl : ∀ u, ∑ v, L u v ≤ 1) :
    ∑ u, ∑ v, conv K L u v ≤ ∑ u, ∑ v, K u v := by
  refine sum_le_sum fun u _ => ?_
  unfold conv
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (h _ _) (hl _)

theorem left_contraction (h : ∀ u v, 0 ≤ L u v) (hk : ∀ v, ∑ u, K u v ≤ 1) :
    ∑ u, ∑ v, conv K L u v ≤ ∑ u, ∑ v, L u v := by
  rw [sum_comm, sum_comm (f := L)]
  refine sum_le_sum fun v _ => ?_
  unfold conv
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (h _ _) (hk _)

namespace Paths
variable (P : Paths X K A) (Q : Paths X L B)

theorem join_bill {f : A → ℝ} {g : B → ℝ} (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) :
    (P.join Q).bill (added f g) ≤ P.bill f + Q.bill g := by
  simp only [bill,join_measure,sum_add_distrib]
  exact add_le_add (right_contraction (P.measure_nn hf) Q.left)
    (left_contraction (Q.measure_nn hg) P.right)

theorem loss_split (u v : V) :
    conv K L u v - (P.join Q).total u v =
      conv (fun a b => K a b - P.total a b) L u v +
        conv P.total (fun a b => L a b - Q.total a b) u v := by
  rw [join_total]
  simp only [conv,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem join_loss : (P.join Q).loss ≤ P.loss + Q.loss := by
  simp only [loss,loss_split,sum_add_distrib]
  exact add_le_add
    (right_contraction (K := fun a b => K a b - P.total a b)
      (fun _ _ => sub_nonneg.mpr (P.total_le _ _)) (fun _ => (Q.st.row _).le))
    (left_contraction (L := fun a b => L a b - Q.total a b)
      (fun _ _ => sub_nonneg.mpr (Q.total_le _ _)) P.right)

end Paths

end LinearCycles.Sampling
end
