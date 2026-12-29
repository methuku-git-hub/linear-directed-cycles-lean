module

public import LinearCycles.LocalFamily

/-! A union of two families costs at most one extra unit in the counting exponent per location. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

open DirectedCycles Region
variable {V : Type} {X : Digraph V} {r : ℕ} {o : ι → V} {L H : ℝ}
namespace Family
variable (F G : Family V Ω)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem joined_count (X : Digraph V) (r : ℕ) (v : V) (n : ℕ) :
    (((F.join G).close X r v).filter fun i => (F.join G).size i = n).card =
       ((F.close X r v).filter fun i => F.size i = n).card +
       ((G.close X r v).filter fun i => G.size i = n).card := by
  rw [← card_disjSum]
  congr 1
  ext i
  cases i
  · rw [mem_filter,inl_mem_disjSum,mem_filter]
    simp only [close,mem_filter,mem_univ]
    rfl
  · rw [mem_filter,inr_mem_disjSum,mem_filter]
    simp only [close,mem_filter,mem_univ]
    rfl

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] in
theorem at_zero (h : ∀ i, 0 < F.size i) (X : Digraph V) (r : ℕ) (v : V) :
    ((F.close X r v).filter fun i => F.size i = 0).card = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun i hi => (h i).ne' (mem_filter.mp hi).2

theorem join_bounds (f : F.Bounds P X r o L H) (g : G.Bounds P X r o L H) :
    (F.join G).Bounds P X r o (L+1) H := by
  constructor
  · rintro (i|i)
    · exact f.positive i
    exact g.positive i
  · rintro (i|i)
    · exact f.length i
    exact g.length i
  · rintro (i|i)
    · exact f.reads i
    exact g.reads i
  · intro v n
    rw [joined_count]
    by_cases h : n = 0
    · subst n
      rw [F.at_zero f.positive,G.at_zero g.positive]
      simp
    have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    rw [Nat.cast_add,add_mul,one_mul,exp_add]
    refine (add_le_add (f.number v n) (g.number v n)).trans ?_
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (n:ℝ)]) (exp_pos _).le
  rintro (i|i)
  · exact f.rare i
  exact g.rare i

end Family

end LinearCycles.Law
end
