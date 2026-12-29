module

public import LinearCycles.SignalScale

/-! Expand the exponential price at the old signal. Bound its pointwise change, including all signals attached to one row. -/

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

def priceChange (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (j : I) (x : Proposals Ω) :=
  exp (signalSlope F.N F.d * F.shift cuts j x) - 1

def tag (F : RoundData I V Ω) (q : Item Ω) (j : I) :=
  if forbids F.D q j then F.Y j else 0

def extra (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (q : Item Ω) (x : Proposals Ω) :=
  ∑ j, F.tag q j * F.priceChange cuts j x

def signalCost (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (i : I) (x : Proposals Ω) :=
  ∑ q ∈ (cuts i).rows, family F.s.item i q * (F.row false q x * F.extra cuts q x)

theorem next_price (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω))
    (q : Item Ω) (x : Proposals Ω) :
    signalPrice F.D (Signals (signalSlope F.N F.d) (F.nextWeak cuts x)) q =
      signalPrice F.D F.Y q + F.extra cuts q x := by
  rw [signalPrice,signalPrice,extra,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : forbids F.D q j
  · simp only [tag,he,↓reduceIte,Signals,Y,nextWeak,priceChange,add_sub_right_comm,mul_add,exp_add]
    ring
  simp [tag,he]

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem tag_nn (F : RoundData I V Ω) (q : Item Ω) (j : I) : 0 ≤ F.tag q j := by
  unfold tag
  split <;> [exact (exp_pos _).le;exact le_rfl]

namespace Ready
variable (hr : F.Ready) (hk : F.GoodCuts cuts) (hs : SignalScale F.N F.d)
include hr hk hs

theorem argument (j : I) (x : Proposals Ω) :
    |signalSlope F.N F.d * F.shift cuts j x| ≤ feeRate F.N/6 := by
  rw [abs_mul,abs_of_nonneg hr.slope_nn]
  linarith only [mul_le_mul_of_nonneg_left (hr.shift_max hk j x) hr.slope_nn,hs.fee]

theorem remainder (j : I) (x : Proposals Ω) :
    |F.priceChange cuts j x - signalSlope F.N F.d * F.shift cuts j x| ≤
      (signalSlope F.N F.d * F.shift cuts j x)^2 :=
  Real.abs_exp_sub_one_sub_id_le (by linarith only [hr.argument hk hs j x,fee_le F.L.large])

theorem change_small (j : I) (x : Proposals Ω) : |F.priceChange cuts j x| ≤ feeRate F.N/3 := by
  let u := signalSlope F.N F.d * F.shift cuts j x
  have he : |u| ≤ feeRate F.N/6 := hr.argument hk hs j x
  have hu : u^2 ≤ |u| := by
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [he,fee_le F.L.large])
  have hh : |F.priceChange cuts j x - u| ≤ u^2 := hr.remainder hk hs j x
  linarith only [hu,he,hh,abs_sub_abs_le_abs_sub (F.priceChange cuts j x) u]

theorem extra_small (hq : 0 < F.s.item q) (x : Proposals Ω) :
    |F.extra cuts q x| ≤ feeRate F.N/3 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ j, F.tag q j * (feeRate F.N/3)) (sum_le_sum fun j _ => ?_) ?_
  · rw [abs_mul,abs_of_nonneg (F.tag_nn q j)]
    exact mul_le_mul_of_nonneg_left (hr.change_small hk hs j x) (F.tag_nn _ _)
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by unfold feeRate; positivity) (hr.signal_le hq)

end Ready
end RoundData

end LinearCycles.ListChoice
end
