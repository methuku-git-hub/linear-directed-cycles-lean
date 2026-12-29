module

public import LinearCycles.PostedColumns

/-! Replace the interpolated multiplier in the signal adjustment by the hard multiplier. The second fee pays for the difference, even when the adjustment is negative. -/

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
variable {cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {H : Finset (I × I)} {C : Finset I} {f : ∀ i, Ω i} {s' : State I V Ω}
  {B' : Board V} {M c₀ : ℝ} {Z : V × V → ℕ → ℝ}

def allowanceRow (F : RoundData I V Ω) (x : Proposals Ω) (q : Item Ω) :=
  if F.sensitive q x then feeRate F.N else 0

namespace Ready
variable (hr : F.Ready)
include hr

theorem fee_sum (x : Proposals Ω) (i : I) (κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)) :
    ∑ q ∈ κ.rows, family F.s.item i q * F.allowanceRow x q ≤ feeRate F.N * F.maximum i x := by
  have hn : 0 ≤ feeRate F.N := by unfold feeRate; positivity
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun q _ _ => mul_nonneg (hr.family_nn i q) (by unfold allowanceRow; split <;> [exact hn;exact le_rfl]))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr.sensitive_mass i x) hn)
  rw [Finset.mul_sum]
  refine sum_le_sum fun q _ => ?_
  unfold allowanceRow
  split <;> simp [mul_comm]

variable (hk : F.GoodCuts cuts) (hs : SignalScale F.N F.d)
include hk hs

theorem replace_rate (hq : 0 < F.s.item q) (x : Proposals Ω) :
    F.row true q x * F.extra cuts q x ≤
      F.row false q x * F.extra cuts q x + F.allowanceRow x q := by
  rw [add_comm,← sub_le_iff_le_add,← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul (hr.difference_rate (F.S.sub_full _ q) x) (hr.extra_small hk hs hq x)
    (abs_nonneg _) (by split <;> norm_num)).trans ?_
  rw [allowanceRow]
  split <;> linarith

theorem posted_direct (hc : F.Compared x B' s') (i : I) (hq : q ∈ (cuts i).rows) :
    (F.posted x B' s' cuts i).net.direct q ≤ (F.moved i true x).direct q +
      family F.s.item i q * (F.row false q x * F.extra cuts q x) +
      family F.s.item i q * F.allowanceRow x q := by
  obtain ⟨hp,hi⟩ := price_low i (hk i) hq
  change family s'.item i q * F.L.prices F.S F.D B' (F.nextY cuts x) s'.item q ≤
    family F.s.item i q * F.direct true q x + _ + _
  simp only [family,hi,↓reduceIte]
  refine (hc.row_price cuts q).trans ?_
  have he := mul_le_mul_of_nonneg_left (hr.replace_rate hk hs hp x) hp.le
  linarith only [he]

end Ready
end RoundData

end LinearCycles.ListChoice
end
