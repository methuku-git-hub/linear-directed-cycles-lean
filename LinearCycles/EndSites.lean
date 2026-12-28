module

public import LinearCycles.GuardPass

/-! The end set contains just the bulk sites outside the deep positions. Its size depends on the width of the end strips, and the mass seeing any one of its sites is below the bulk cutoff. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sites
open Finset Pieces Real
open scoped Classical

variable {Ω I V : Type} [Fintype Ω] [Fintype V] {N D K M s : ℕ} {a : I} {v : V}
variable {δ ρ σ τ η μ : ℝ} {S : Finset V}

open Guards
namespace Family
variable {D₂ F₀ : ℕ} {F : Family Ω I V} {o : Ω}

def endBulk (F : Family Ω I V) (N D₂ : ℕ) (o : Ω) :=
  ((F.slots \ F.deep).image (F.visit o)).filter (F.bulk N D₂)

omit [Fintype V] in
theorem mem_endBulk :
    v ∈ F.endBulk N D₂ o ↔ (∃ a ∈ F.slots, a ∉ F.deep ∧ F.visit o a = v) ∧ F.bulk N D₂ v := by
  simp only [endBulk,mem_filter,mem_image,mem_sdiff,and_assoc]

theorem end_mass (F : Family Ω I V) (N D₂ : ℕ) (v : V) :
    (∑ o, if v ∈ F.endBulk N D₂ o then F.start N D₂ o else 0) ≤ cutoff N D₂ := by
  by_cases hh : F.bulk N D₂ v
  · refine le_trans (sum_le_sum fun o _ => ?_) (le_of_lt (show F.site v < _ from hh))
    change (if v ∈ F.endBulk N D₂ o then F.start N D₂ o else 0) ≤ F.law.mass o * throughSite F.slots (F.visit o) v
    split
    next hv =>
      obtain ⟨a,ha,_,he⟩ := (mem_endBulk.mp hv).1
      have he' : throughSite F.slots (F.visit o) v = 1 :=
        ite_eq_left (show ∃ a ∈ F.slots, F.visit o a = v from ⟨a,ha,he⟩)
      rw [he',mul_one]
      exact (F.start_le _ _ _).2
    exact mul_nonneg (F.law.nonneg _) (throughSite_unit _ _ _).1
  simp only [mem_endBulk,hh,and_false,ite_false,sum_const_zero]
  unfold cutoff
  positivity

omit [Fintype V] in
theorem Prepared.end_card {r : ℕ} (h : F.Prepared (r+3) D₂ N) (o : Ω) :
    (F.endBulk N D₂ o).card ≤ windowSize r N := by
  refine (card_le_card (filter_subset _ _)).trans (card_image_le.trans (h.ends.trans ?_))
  exact Nat.mul_le_mul_right _ (by omega)

end Family

end LinearCycles.Sites
end
