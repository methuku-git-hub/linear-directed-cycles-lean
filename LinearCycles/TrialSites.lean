module

public import LinearCycles.TrialMeans

/-! Aggregate site and pair loads of the independent proposals, including families that have already left. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v : V} {N : ℕ}
variable {s t : State I V Ω}
variable {p : ℝ}
variable (h : D.Trial s p) {T : I → V → ℝ}

structure Pins [Fintype V] (D : Lists I V Ω) (T : I → V → ℝ) (N : ℕ) : Prop where
  outside : ∀ i v, v ∉ D.ends i → T i v = 0
  nn : ∀ i v, 0 ≤ T i v
  peak : ∀ i v, T i v ≤ pinPeak N
  column : ∀ v, ∑ i, T i v ≤ pinCap N
  row : ∀ i, ∑ v, T i v ≤ endCount N

def Capped (D : Lists I V Ω) (s : State I V Ω) (T : I → V → ℝ) :=
  ∀ i ∈ s.waiting, ∀ v ∈ D.ends i, D.site s i v ≤ T i v

omit [DecidableEq I] in
theorem Capped.bound [Fintype V] (hc : D.Capped s T) (ht : D.Pins T N)
    (hv : v ∈ D.ends i) : D.site s i v ≤ T i v := by
  by_cases hi : i ∈ s.waiting
  · exact hc _ hi v hv
  rw [site_gone _ hi]
  exact ht.nn i v

omit [DecidableEq I] in
theorem Capped.total [Fintype V] (hc : D.Capped s T) (ht : D.Pins T N) (v : V) :
    (∑ i ∈ s.waiting, if v ∈ D.ends i then D.site s i v else 0) ≤ pinCap N := by
  refine le_trans ?_ (ht.column v)
  refine le_trans (b := ∑ i ∈ s.waiting, T i v) (sum_le_sum fun i hi => ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ht.nn i v)
  split
  next hv => exact hc i hi v hv
  exact ht.nn i v

namespace Trial

theorem visits (v : V) :
    Rejection.labelLoad h.law D.offered v ≤ 2*p*(∑ i ∈ s.waiting, D.site s i v) := by
  rw [sum_subset (subset_univ s.waiting) (f := fun i => D.site s i v)
    (fun i _ hi => site_gone D hi v),Finset.mul_sum]
  exact sum_le_sum fun i _ => h.site i v

theorem end_visits [Fintype V] (hc : D.Capped s T) (ht : D.Pins T N) (v : V) :
    (∑ i, if v ∈ D.ends i then (h.law i).prob (fun a => v ∈ D.offered i a) else 0)
    ≤ 2*p*pinCap N := by
  have hp := h.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht.column v) (by positivity : 0 ≤ 2*p))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  next hv => exact (h.site i v).trans (mul_le_mul_of_nonneg_left (hc.bound ht hv) (by positivity))
  exact mul_nonneg (by positivity) (ht.nn _ _)

theorem strong_pair (v z : V) :
    (∑ i, if D.strong i v then
      (h.law i).prob (fun a => v ∈ D.offered i a ∧ z ∈ D.offered i a) else 0)
    ≤ 2*p*D.pairStrong s v z := by
  have he : D.pairStrong s v z = ∑ i, if D.strong i v then D.pairSite s i v z else 0 := by
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    simp [pair_gone D hi]
  rw [he,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  split <;> [exact h.pair i v z; simp]

end Trial

end Lists

end LinearCycles.ListChoice
end
