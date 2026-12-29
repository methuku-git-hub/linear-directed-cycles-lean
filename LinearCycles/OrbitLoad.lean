module

public import LinearCycles.OrbitLoss
public import LinearCycles.RawMoments

/-! With a uniform translating frame, the cost at one site summed over all starts is bounded by the total cost in the identity frame, also for a partial law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Pieces Tests
variable {w : A → ℝ} {F G : A → V} {f : Aut X × A → V → ℝ}
  (ht : VertexTransitive X) (v : V)

include ht in
theorem orbit_site (h : ∀ g : Aut X, ∀ z, f (g,z) v = f (1,z) (g⁻¹ • v)) :
    Fintype.card V * (flat (Aut X)).mean (fun g => ∑ z, w z * f (g,z) v) =
      ∑ z, w z * ∑ u, f (1,z) u := by
  simp_rw [Finset.mul_sum (s := (univ : Finset V))]
  rw [sum_comm (s := (univ : Finset A))]
  refine Eq.trans ?_ (flat_sum ht v (fun u => ∑ z, w z * f (1,z) u))
  apply congrArg ((Fintype.card V:ℝ) * ·)
  refine Fintype.sum_equiv (Equiv.inv (Aut X)) _ _ fun g => ?_
  simp only [flat,h,Equiv.inv_apply]

namespace Paths
variable (st : Stochastic X K) (hw : ∀ z, 0 ≤ w z)
    (hs : ∀ u v, translates X w F G u v ≤ K u v)

include ht
theorem orbit_site_bill (hb : 0 ≤ b) (hc : ∀ z, ∑ u, f (1,z) u ≤ b)
    (h : ∀ g : Aut X, ∀ z, f (g,z) v = f (1,z) (g⁻¹ • v)) :
    (orbit st hw hs).bill (fun z => f z v) ≤ b := by
  have hl := (orbit st hw hs).loss_nn
  rw [orbit_loss] at hl
  let _ : Nonempty V := ⟨v⟩
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  have hm := sub_nonneg.mp (nonneg_of_mul_nonneg_right hl hn)
  rw [orbit_bill,orbit_site ht v h]
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hc z) (hw z)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hb hm

omit ht in
theorem mix_bound {T : I → Type} [∀ i, Fintype (T i)] {U : I → Kernel V}
    (P : ∀ i, Paths X (U i) (T i)) {m : I → ℝ} (hm : ∀ i, 0 ≤ m i) (hs : ∑ i, m i = 1)
    (f : ∀ i, T i → ℝ) (hu : ∀ i, (P i).bill (f i) ≤ b) :
    (mixture P hm hs).bill (fun z => f z.1 z.2) ≤ b := by
  rw [mixture_bill]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (hm i)).trans_eq ?_
  rw [← Finset.sum_mul,hs,one_mul]

end Paths

end LinearCycles.Sampling
end
