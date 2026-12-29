module

public import LinearCycles.JoinSums

/-! Comparison of the shared-label sum with two walk measures joined at one common vertex. Only a lower bound on the common mass is used. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Prune Tests Tour Allocation
variable {r : ℕ} {D τ p m ξ L₀ : ℝ} {T : Triple V} {E : Digraph V}
  {Z : Finset V} {o : V} {f g : A → ℝ}
variable {J : Arc V → V → ℝ} {q : Turn V} {e h k : Arc V}
variable {W : Kernel V} (P : Paths X (two (Q K)) A) (a : Rates p J)
variable (hF : Frame X r K D τ m T E Z)
  (he : ∀ u j v, P.rejected u j v → T u j v = 0)
  (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)

def joinedBill (f g : A → ℝ) :=
  ∑ v, (∑ u, P.measure f u v) * ∑ w, P.measure g v w

include hF hf hg

theorem paired_nn (e h k : Arc V) :
    0 ≤ pairedLabel P (joint T Z o) T f g e h k :=
  sum_nonneg fun _ _ => mul_nonneg ((hF.marginals o).nonneg _ _)
    (mul_nonneg (before_nn P hF hf _ _) (after_nn P hF hg _ _ _))

include he

theorem joined_bridge :
    (∑ e ∈ Z ×ˢ Z, ∑ k ∈ Z ×ˢ Z,
      pairedLabel P (joint T Z o) T f g e (middleArc e k) k) ≤
        512*m^2 * joinedBill P f g := by
  have hh : 1/2 ≤ Kernel.mass T o := le_trans (by linarith [hF.small] : (1:ℝ)/2 ≤ 1-2*τ) (hF.pr.mass o)
  have hm := hF.hb
  rw [joint_total,joinedBill,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  have hu : 0 ≤ ∑ u, P.measure f u v := sum_nonneg fun _ _ => P.measure_nn hf _ _
  have hv : 0 ≤ ∑ w, P.measure g v w := sum_nonneg fun _ _ => P.measure_nn hg _ _
  rw [div_le_iff₀ (hF.pos _)]
  refine le_trans (mul_le_mul (incoming_bridge P hF he hf v) (outgoing_bridge P hF he hg v)
    (outgoing_nn P hF hg _) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  exact le_of_eq (by ring)

end LinearCycles.Sampling
end
