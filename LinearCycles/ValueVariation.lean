module

public import LinearCycles.RoundVariation

/-! Bound the change of the full preliminary value, before fees, by a sum of old row and column charges. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace RoundData
open Lists Scheme Limits
variable [Fintype V] {F : RoundData I V Ω} {q t : Item Ω}
    {c : Item Ω ⊕ Item Ω} {R U : Retained V} {i j l : I} {a : V × V}
    {x y : Proposals Ω} {v z : V} {w u : ℝ} {b : Bool}
    {κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {b' : Bool} {h : ℝ} {r e : Item Ω → ℝ} {g : Item Ω ⊕ Item Ω → ℝ}
namespace Ready
variable (hr : F.Ready)
include hr

theorem mass_change
    (ha : ∀ q, |F.row b q x - F.row b' q y| ≤ r q) (i : I) :
    |F.mass i b x - F.mass i b' y| ≤ ∑ q, family F.s.item i q * r q := by
  rw [RoundData.mass,RoundData.mass,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ =>
    Charges.changes_by (hr.family_nn i q) (ha q))

theorem value_change (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ)
    (ha : ∀ q R, F.S.Subrule F.D q R → |F.change b q R x - F.change b' q R y| ≤ r q)
    (he : ∀ q, |F.clipped q x - F.clipped q y| ≤ e q)
    (hc : ∀ c, |F.col b c x - F.col b' c y| ≤ g c) :
    |F.value i κ b x - F.value i κ b' y| ≤
      (∑ q, family F.s.item i q * (12*r q + 3*e q)) +
      ∑ c, (F.old i).net.altCol κ c * (6*g c) := by
  have hrow (q) : |F.row b q x - F.row b' q y| ≤ r q := ha _ _ (F.S.sub_full _ _)
  have hd : |(F.moved i b x).cost κ - (F.moved i b' y).cost κ| ≤
      (∑ q, family F.s.item i q * (3*r q + 3*e q + 6*r q)) +
      ∑ c, (F.old i).net.altCol κ c * (6*g c) := by
    refine Charges.variation (hr.valid i) hk.1 hr.discount_range (fun c => hr.col_range b c x)
      (fun q => ⟨(hr.row_bounds b' q y).1, (hr.row_bounds b' q y).2.trans (by norm_num)⟩)
      hrow (e := fun q => 3*r q + 3*e q) (d := fun q => F.direct b q x)
      (d' := fun q => F.direct b' q y) ?_ ?_ hc
    · exact fun q hq => hr.direct_change (price_low i hk hq).1 (ha q) (he q)
    intro q
    have hr' := (abs_nonneg _).trans (hrow q)
    have he' := (abs_nonneg _).trans (he q)
    positivity
  rw [value,value,mass_eq,mass_eq,add_sub_add_comm]
  have hm := (square_shift (hr.mass_range hi b x) (hr.mass_range hi b' y)).trans
    (mul_le_mul_of_nonneg_left (hr.mass_change hrow i) (by norm_num))
  refine (abs_add_le _ _).trans ((add_le_add hm hd).trans_eq ?_)
  rw [← add_assoc,Finset.mul_sum,← sum_add_distrib]
  exact congrArg (· + _) (sum_congr rfl fun _ _ => by ring)

end Ready
end RoundData

end LinearCycles.ListChoice
end
