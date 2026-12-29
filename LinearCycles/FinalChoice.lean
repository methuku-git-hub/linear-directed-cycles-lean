module

public import LinearCycles.FinalScale

/-! From the terminal site loads and end intersections, select pairwise disjoint lists of positive probability in all remaining families. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable (D : Lists I V Ω) (P : ∀ i, Law (Ω i)) {i j : I} {v : V}
    {q : Ω j} {a : Ω i}
variable {D P} {N : ℕ} (h : D.Last P N) (hs : FinalScale N)
include h hs

omit [DecidableEq I] in
theorem Last.single (i j : I) (q : Ω j) : single P D.blocks i j q ≤ blockerCap N := by
  refine (D.single_bound P i j q).trans (le_trans ?_ hs.single)
  calc
    _ ≤ ∑ v ∈ D.sites j q, ((if v ∈ D.ends i then ListChoice.peak N else 0) + bulkPeak N) := by
      refine sum_le_sum fun v _ => ?_
      split
      · exact (h.peak i v).trans (le_add_of_nonneg_right (by unfold bulkPeak; positivity))
      next hv => rw [zero_add]; exact h.bulk i v hv
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (h.ends i j q) (by unfold ListChoice.peak; positivity))
        (mul_le_mul_of_nonneg_right (h.length j q) (by unfold bulkPeak; positivity))

omit [DecidableEq I] in
theorem Last.incoming (i : I) : ∑ j, pair P D.blocks i j ≤ incomingCap N := by
  refine (D.target_bound P i).trans (le_trans ?_ ((P i).mean_const (incomingCap N)).le)
  refine Law.mono _ fun a => le_trans ?_ hs.target
  refine add_le_add ?_ ?_
  · refine (sum_le_sum fun v _ => h.strong v).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h.length i a) (by unfold strongPeak; positivity)
  rw [← sum_filter]
  refine (sum_le_sum fun v _ => h.total v).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h.ends i i a) (by unfold totalPeak; positivity)

omit [DecidableEq I] in
theorem Last.outgoing (j : I) : ∑ i, pair P D.blocks i j ≤ outgoingCap N := by
  refine (D.outside_bound P j).trans (le_trans ?_ ((P j).mean_const (outgoingCap N)).le)
  refine Law.mono _ fun q => (sum_le_sum fun v _ => (h.total v).trans hs.one).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact h.length _ _

omit [DecidableEq I] in
theorem Last.estimates : Estimates P D.blocks (blockerCap N) (incomingCap N) (outgoingCap N) :=
  ⟨by unfold blockerCap; positivity,h.single hs,h.incoming hs,h.outgoing hs⟩

theorem Last.choose :
    ∃ f : ∀ i, Ω i, (∀ i, (P i).mass (f i) ≠ 0) ∧
      ∀ i j, i ≠ j → Disjoint (D.sites i (f i)) (D.sites j (f j)) := by
  obtain ⟨f,hm,hf⟩ := (h.estimates hs).finish D.self_clear hs.budget
  exact ⟨f,hm,fun i j hij => D.separate hij (hf i j) (hf j i)⟩

end Lists

end LinearCycles.ListChoice
end
