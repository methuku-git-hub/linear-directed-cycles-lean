module

public import LinearCycles.WaitingBounds

/-! Numerical exit conditions in terms of unnormalized weights. The end loads use the fixed pin budgets. At every other occurrence the diagonal strong-site bound applies. -/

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
open Filter Sampling

def pinPeak (N : ℕ) := (N:ℝ)^(-(9:ℝ)/1000)
def pinCap (N : ℕ) := (N:ℝ)^(-(1:ℝ)/1000)
def smallLoad (N : ℕ) := (N:ℝ)^(-(12:ℝ))
def exitLoad (N : ℕ) := 2*(N:ℝ)^(-(10:ℝ))

structure ExitScale (N : ℕ) : Prop where
  last : FinalScale N
  small : smallLoad N ≤ pinPeak N
  bulk : 2 * smallLoad N ≤ bulkPeak N
  strong : 2 * exitLoad N ≤ strongPeak N
  total : exitLoad N ≤ pinCap N

theorem exit_scale : ∀ᶠ N in atTop, ExitScale N := by
  filter_upwards [final_scale,scale_compare 2 (by norm_num : -(12:ℝ) < -10),
    scale_compare 4 (by norm_num : -(10:ℝ) < -8),
    scale_compare 2 (by norm_num : -(10:ℝ) < -1/1000)]
    with N hN hb hs ht
  refine ⟨hN,rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.positive) (by norm_num),hb,?_,ht⟩
  unfold exitLoad strongPeak
  linarith only [hs]

def rawAmount (s : State I V Ω) (i : I) := ∑ a, s.weight i a
def skipped (D : Lists I V Ω) (s : State I V Ω) (i : I) :=
  ∑ a with ¬ D.clear s i a, s.weight i a

omit [Fintype I] [DecidableEq I] in
theorem split_mass (D : Lists I V Ω) (s : State I V Ω) (i : I) :
    D.amount s i + D.skipped s i = rawAmount s i := by
  rw [amount,skipped,sum_filter,rawAmount,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases he : D.clear s i a <;> simp [eligible,he]

structure Exit (D : Lists I V Ω) (s : State I V Ω) (N : ℕ) : Prop where
  short : D.Short N
  lower : ∀ i ∈ s.waiting, 8/10 ≤ rawAmount s i
  skip : ∀ i ∈ s.waiting, D.skipped s i ≤ 1/100
  end_cap : ∀ i ∈ s.waiting, ∀ v ∈ D.ends i, D.site s i v ≤ pinPeak N
  bulk : ∀ i ∈ s.waiting, ∀ v ∉ D.ends i, D.site s i v ≤ smallLoad N
  pins : ∀ v, (∑ i ∈ s.waiting, if v ∈ D.ends i then D.site s i v else 0) ≤ pinCap N
  strong : ∀ v, D.throughStrong s v ≤ exitLoad N

omit [Fintype I] [DecidableEq I] in
theorem through_all (D : Lists I V Ω) (s : State I V Ω) (v : V) :
    (∑ i ∈ s.waiting, D.site s i v) ≤
      (∑ i ∈ s.waiting, if v ∈ D.ends i then D.site s i v else 0) + D.throughStrong s v := by
  rw [throughStrong,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : v ∈ D.ends i
  · rw [ite_eq_left h]
    refine le_add_of_nonneg_right ?_
    split <;> [exact site_nn _ _ _ _; exact le_rfl]
  rw [ite_eq_right h,ite_eq_left (D.covers i v h),zero_add]

variable (h : D.Exit s N) (hs : ExitScale N)
include h hs

omit [Fintype I] [DecidableEq I] in
theorem Exit.terminal : D.Terminal s N := by
  refine ⟨h.short,?_,?_,?_,?_,?_⟩
  · intro i hi
    linarith only [h.lower _ hi,h.skip _ hi,D.split_mass s i]
  · intro i hi v
    change 2 * _ ≤ 2 * pinPeak N
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)
    by_cases hv : v ∈ D.ends i
    · exact h.end_cap i hi v hv
    exact (h.bulk i hi v hv).trans hs.small
  · intro i hi v hv
    exact (mul_le_mul_of_nonneg_left (h.bulk i hi v hv) (by norm_num : (0:ℝ) ≤ 2)).trans hs.bulk
  · intro v
    change 2 * _ ≤ 4 * pinCap N
    linarith only [D.through_all s v,h.pins v,(h.strong v).trans hs.total]
  exact fun v => (mul_le_mul_of_nonneg_left (h.strong v) (by norm_num : (0:ℝ) ≤ 2)).trans hs.strong

omit [Fintype I] [DecidableEq I] in
theorem Exit.solve [∀ i, Nonempty (Ω i)] : D.solution s := (h.terminal hs).solve hs.last

end Lists

end LinearCycles.ListChoice
end
