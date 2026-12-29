module

public import LinearCycles.PointFamily

/-! Rescale the integer size of every event in a family without changing its support or the condition for success. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

open DirectedCycles
variable {V : Type} {X : Digraph V} {r : ℕ} {o : ι → V} {L H L' H' : ℝ}
namespace Family
variable (F : Family V Ω) {s : ℕ}

abbrev stretch (s : ℕ) : Family V Ω where
  Id := F.Id
  size i := s * F.size i
  centers := F.centers
  bad := F.bad

theorem stretch_bounds (h : F.Bounds P X r o L H) (hs : 0 < s)
    (hl : L ≤ L'*s) (hh : H'*s ≤ H) :
    (F.stretch s).Bounds P X r o L' H' := by
  refine ⟨fun i => Nat.mul_pos hs (h.positive i),
    fun i => (h.length i).trans (Nat.le_mul_of_pos_left _ hs),h.reads,?_,?_⟩
  · intro v n
    by_cases he : ∃ m, n = s*m
    · obtain ⟨m,rfl⟩ := he
      have hu : ((F.stretch s).close X r v).filter (fun i => (F.stretch s).size i = s*m) ⊆
          (F.close X r v).filter (fun i => F.size i = m) := by
        intro i hi
        obtain ⟨hi,hi'⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨hi,Nat.eq_of_mul_eq_mul_left hs hi'⟩
      refine (Nat.cast_le.mpr (card_le_card hu)).trans ((h.number v m).trans (exp_le_exp.mpr ?_))
      rw [Nat.cast_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
    have hz : ((F.stretch s).close X r v).filter (fun i => (F.stretch s).size i = n) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i hi => he ⟨_,(mem_filter.mp hi).2.symm⟩
    rw [hz,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  intro i
  refine (h.rare i).trans (exp_le_exp.mpr ?_)
  change _ ≤ -H' * ((s * F.size i:ℕ):ℝ)
  rw [Nat.cast_mul,← mul_assoc,neg_mul H']
  exact mul_le_mul_of_nonneg_right (neg_le_neg hh) (Nat.cast_nonneg _)

end Family

end LinearCycles.Law
end
