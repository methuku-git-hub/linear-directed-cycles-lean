module

public import LinearCycles.CommonRows
public import LinearCycles.FrameRecords

/-! Endpoint masses for retained walk outcomes. The missing mass measures failures without conditioning. Charges sum over every starting point with unit mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

structure Paths (X : Digraph V) (K : Kernel V) (A : Type) [Fintype A] where
  st : Stochastic X K
  value : V → V → A → ℝ
  nonneg : ∀ u v z, 0 ≤ value u v z
  cap : ∀ u v, ∑ z, value u v z ≤ K u v
  invariant : ∀ g : Automorphism X, ∀ u v,
    ∑ z, value (g.toEquiv u) (g.toEquiv v) z = ∑ z, value u v z

namespace Paths
variable (P : Paths X K A)

def total : Kernel V := fun u v => ∑ z, P.value u v z
def loss := ∑ u, ∑ v, (K u v - P.total u v)
def measure (f : A → ℝ) : Kernel V := fun u v => ∑ z, P.value u v z * f z
def bill (f : A → ℝ) := ∑ u, ∑ v, P.measure f u v

theorem total_nn (u v : V) : 0 ≤ P.total u v := sum_nonneg fun _ _ => P.nonneg _ _ _
theorem total_le (u v : V) : P.total u v ≤ K u v := P.cap u v

theorem left (u : V) : ∑ v, P.total u v ≤ 1 :=
  (sum_le_sum fun _ _ => P.total_le _ _).trans_eq (P.st.row _)

theorem right (v : V) : ∑ u, P.total u v ≤ 1 :=
  (sum_le_sum fun _ _ => P.total_le _ _).trans_eq (P.st.col _)

theorem loss_nn : 0 ≤ P.loss :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sub_nonneg.mpr (P.total_le _ _)

theorem loss_eq : P.loss = (Fintype.card V:ℝ) - ∑ u, ∑ v, P.total u v := by
  simp only [loss,sum_sub_distrib,P.st.row,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem measure_nn {f : A → ℝ} (hf : ∀ z, 0 ≤ f z) (u v : V) : 0 ≤ P.measure f u v :=
  sum_nonneg fun _ _ => mul_nonneg (P.nonneg _ _ _) (hf _)

theorem bill_nn {f : A → ℝ} (hf : ∀ z, 0 ≤ f z) : 0 ≤ P.bill f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => P.measure_nn hf _ _

theorem bill_zero : P.bill (fun _ => 0) = 0 := by simp [bill,measure]

def full (h : Stochastic X K) : Paths X K Unit where
  st := h
  value u v _ := K u v
  nonneg u v _ := h.nonneg u v
  cap := by simp
  invariant := by simp [h.inv]

theorem full_loss (h : Stochastic X K) : (full h).loss = 0 := by simp [loss,total,full]

end Paths

end LinearCycles.Sampling
end
