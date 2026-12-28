module

public import LinearCycles.PathMass

/-! Mixtures of constituents with different record types. Retention uses the original mixing weights throughout. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

namespace Paths
variable {F : I → Kernel V} {T : I → Type} [∀ i, Fintype (T i)] (P : ∀ i, Paths X (F i) (T i))
  {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)

def blendValue (w : I → ℝ) (u v : V) (z : Sigma T) := w z.1 * (P z.1).value u v z.2

theorem blend_sum (w : I → ℝ) (u v : V) :
    ∑ z, blendValue P w u v z = ∑ i, w i * (P i).total u v := by
  simp only [Fintype.sum_sigma,blendValue,total,← Finset.mul_sum]

def mixture (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : Paths X (blend w F) (Sigma T) where
  st := blend_stochastic hw hs (fun i => (P i).st)
  value := blendValue P w
  nonneg _ _ _ := mul_nonneg (hw _) ((P _).nonneg _ _ _)
  cap u v := by
    rw [blend_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((P i).total_le u v) (hw i)
  invariant g u v := by
    rw [blend_sum,blend_sum]
    exact sum_congr rfl fun i _ => congrArg (w i * ·) ((P i).invariant g u v)

theorem blend_total (f : I → V → V → ℝ) (w : I → ℝ) :
    (∑ u, ∑ v, ∑ i, w i * f i u v) = ∑ i, w i * ∑ u, ∑ v, f i u v := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm (f := fun i u => ∑ v, w i * f i u v)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem mixture_loss : (mixture P hw hs).loss = ∑ i, w i * (P i).loss := by
  have hh (u v : V) : blend w F u v - (mixture P hw hs).total u v =
      ∑ i, w i * (F i u v - (P i).total u v) := by
    change blend w F u v - (∑ z, blendValue P w u v z) = _
    rw [blend_sum,blend,← sum_sub_distrib]
    simp [mul_sub]
  simp only [loss,hh]
  exact blend_total (fun i u v => F i u v - (P i).total u v) w

theorem mixture_bill (f : ∀ i, T i → ℝ) :
    (mixture P hw hs).bill (fun z => f z.1 z.2) = ∑ i, w i * (P i).bill (f i) := by
  have hh (u v : V) : (mixture P hw hs).measure (fun z => f z.1 z.2) u v =
      ∑ i, w i * (P i).measure (f i) u v := by
    simp only [measure,Fintype.sum_sigma,mixture,blendValue,mul_assoc,← Finset.mul_sum]
  simp only [bill,hh]
  exact blend_total (fun i => (P i).measure (f i)) w

end Paths

end LinearCycles.Sampling
end
