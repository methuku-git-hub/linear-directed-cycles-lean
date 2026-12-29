module

public import LinearCycles.BidSlack

/-! One local event covers the saturation losses of every feasible allocation, even when the allocation is chosen after looking at all offers. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Allocation Sampling
variable {I : Type} [Fintype I] [DecidableEq I] (C : Rules I (fun _ : I => Bool))
  {J : Finset I} {y : I → Bool} {s : C.Id → ℝ} {K Q D r : ℝ}

def mark (J : Finset I) (i : I) : ℝ := if i ∈ J then 1 else 0

omit [Fintype I] in
theorem mark_nn (J : Finset I) (i : I) : 0 ≤ mark J i := by unfold mark; split <;> norm_num

omit [Fintype I] in
theorem mark_one (J : Finset I) (i : I) : mark J i ≤ 1 := by unfold mark; split <;> norm_num

def danger (J : Finset I) (u : ℝ) (k : ℕ) := risk C.uses C.fee (mark J) u ((k:ℝ)^2*1)

theorem mark_sum (J : Finset I) (f : I → ℝ) :
    ∑ i, mark J i * f i = ∑ i ∈ J, f i := by
  simp [mark,ite_mul]

variable {u : ℝ}

theorem saturated_count (hs : Feasible C.uses (fun i => C.fee i y) s) :
    ((J \ C.survivors s).card:ℝ) ≤ ∑ i, mark J i * through C.uses s i := by
  rw [mark_sum]
  have hn (i : I) (_ : i ∈ J) : 0 ≤ through C.uses s i :=
    sum_nonneg (fun j _ => hs.pos j)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show J \ C.survivors s ⊆ J from sdiff_subset)
    (fun i hi _ => hn i hi))
  have hh : ∀ i ∈ J \ C.survivors s, 1 ≤ through C.uses s i := fun i hi =>
    le_of_not_gt (fun h => (mem_sdiff.mp hi).2 ((C.survivors_iff _ _).mpr h))
  simpa using sum_le_sum hh

theorem dangerous (hk : 0 < k) (hd : C.rank k)
    (hs : Feasible C.uses (fun i => C.fee i y) s)
    (hh : u ≤ ((J \ C.survivors s).card:ℝ)) :
    danger C J u k y := by
  exact risk_of_feasible C.uses C.fee (mark J) (mark_nn _)
    (by exact_mod_cast hk : 0 < (k:ℝ)) (by norm_num : (0:ℝ) < 1)
    (fun i => Nat.cast_le.mpr (hd i)) (mark_one J) hs
    (hh.trans (saturated_count C hs))

end LinearCycles.Cascade
end
