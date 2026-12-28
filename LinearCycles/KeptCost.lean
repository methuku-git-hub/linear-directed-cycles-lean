module

public import LinearCycles.LengthLoss

/-! Controlling all row differences after removing rare lengths and normalizing. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Kernel
open DirectedCycles Finset Subdivision
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {K L : Kernel V}

variable {I : Type} [Fintype I] {w : I → ℝ} {len : I → ℕ} {F : I → Kernel V}
variable {p : I → Prop} [DecidablePred p]

def kept (p : I → Prop) [DecidablePred p] (w : I → ℝ) (F : I → Kernel V) :=
  blend (normalize p w) (fun i => F i.val)

theorem normalize_sum (h : 0 < retainedMass p w) : ∑ i, normalize p w i = 1 := by
  unfold normalize
  rw [← sum_div]
  exact div_self h.ne'

theorem restrict_law (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hf : ∀ i, Stochastic X (F i)) (p : I → Prop) [DecidablePred p] (a b : V) :
    0 ≤ blend w F a b - retainedMass p w * kept p w F a b := by
  apply sub_nonneg.mpr
  by_cases he : retainedMass p w = 0
  · rw [he,zero_mul]; exact (blend_stochastic hw hs hf).nonneg _ _
  unfold kept blend normalize
  rw [Finset.mul_sum,← Fintype.sum_subtype_add_sum_subtype p (fun i => w i * F i a b)]
  simp_rw [← mul_assoc,mul_div_cancel₀ _ he]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (hw _) ((hf _).nonneg _ _))

theorem kept_cost (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hf : ∀ i, Stochastic X (F i)) (hp : 0 < retainedMass p w) (a b : V) :
    retainedMass p w * variation (kept p w F) a b ≤ variation (blend w F) a b + 2 * (1 - retainedMass p w) := by
  let G := blend w F
  let H := kept p w F
  let D (u v : V) := G u v - retainedMass p w * H u v
  have hG := blend_stochastic hw hs hf
  have hH : Stochastic X H := blend_stochastic (fun i => div_nonneg (hw _) hp.le)
    (normalize_sum hp) (fun i => hf i.val)
  have hd (u) : ∑ v, D u v = 1 - retainedMass p w := by
    unfold D
    rw [sum_sub_distrib,← Finset.mul_sum,hG.row,hH.row,mul_one]
  rw [two_mul,← hd a]
  conv_rhs => rhs; rhs; rw [hd a,← hd b]
  rw [variation,variation,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← abs_of_pos hp,← abs_mul,mul_sub]
  apply abs_le.mpr
  have h₁ := restrict_law hw hs hf p a z
  have h₂ := restrict_law hw hs hf p b z
  unfold D G H
  constructor <;> linarith [le_abs_self (blend w F a z - blend w F b z),
    neg_le_abs (blend w F a z - blend w F b z)]

theorem kept_smooth (inj : Function.Injective len) (hlen : ∀ i, 10^5 < len i)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hf : ∀ i, Stochastic X (F i))
    {a b : V} (hc : variation (blend w F) a b ≤ 1 / 10^5) :
    variation (kept (Retain w len) w F) a b ≤ 1 / 10^4 := by
  have hu := kept_mass inj (by decide) hlen hs
  norm_num at hu
  have hp : 0 < retainedMass (Retain w len) w := by linarith
  apply le_of_mul_le_mul_left _ hp
  linarith [kept_cost hw hs hf hp a b]

end LinearCycles.Kernel
end
