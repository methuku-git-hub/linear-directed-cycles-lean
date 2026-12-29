module

public import LinearCycles.CutAverage

/-! The decrease in the interaction exponent cancels the overlap term in the product estimate. The increase of a premium may depend on both multipliers. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

namespace Charges
variable {X : Type} [Fintype X] {P : Law X} {u v s : ℝ} {f g h : X → ℝ}

structure Increase (P : Law X) (v : ℝ) (h : X → ℝ) : Prop where
  low : ∀ x, 1 ≤ h x
  high : ∀ x, h x ≤ 2
  mean : P.mean (fun x => h x-1) ≤ v

theorem constant_increase (P : Law X) (hv : 0 ≤ v) : Increase P v (fun _ => 1) :=
  ⟨fun _ => le_rfl,fun _ => by norm_num,by simpa using hv⟩

theorem discount_mean (hs : 0 ≤ s) (hu : 0 ≤ u)
    (he : P.mean f ≤ 1+s+u) : P.mean (fun x => exp (-s) * f x) ≤ 1+u := by
  rw [Law.scale,exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  have hh : 1 ≤ exp s := one_le_exp_iff.mpr hs
  linarith only [he,add_one_le_exp s,mul_le_mul_of_nonneg_left hh hu]

theorem Increase.product (hi : Increase P v h) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 3) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 3)
    (he : P.mean (fun x => f x * g x) ≤ 1+s+u) :
    P.mean (fun x => exp (-s) * (f x * (g x * h x))) ≤ 1+u+9*v := by
  have hb (x : X) : exp (-s) * (f x * g x) ≤ 9 := by
    refine (mul_le_of_le_one_left (mul_nonneg (hf x).1 (hg x).1)
      (exp_le_one_iff.mpr (neg_nonpos.mpr hs))).trans ?_
    exact (mul_le_mul (hf x).2 (hg x).2 (hg x).1 (by norm_num)).trans_eq (by norm_num)
  refine le_trans (b := P.mean (fun x => exp (-s)*(f x*g x) + 9*(h x-1))) (P.mono fun x => ?_) ?_
  · linarith only [mul_le_mul_of_nonneg_right (hb x) (sub_nonneg.mpr (hi.low x))]
  rw [Law.plus,P.scale 9]
  exact add_le_add (discount_mean hs hu he) (mul_le_mul_of_nonneg_left hi.mean (by norm_num))

theorem Increase.single (hi : Increase P v h) (hu : 0 ≤ u)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 3) (he : P.mean g ≤ 1+u) :
    P.mean (fun x => g x * h x) ≤ 1+u+9*v := by
  have hh := hi.product (f := fun _ => 1) (s := 0) le_rfl hu
    (fun _ => ⟨zero_le_one,by norm_num⟩) hg (by simpa using he)
  simpa only [neg_zero,exp_zero,one_mul] using hh

end Charges

end LinearCycles.ListChoice
end
