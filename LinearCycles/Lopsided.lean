module

public import DirectedCycles.LocalLemma

/-! An additive lopsided local lemma for counting measure. It only
requires upper bounds when avoiding non-neighbors. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Lopsided
open Finset
open scoped Classical

variable {Ω I : Type} (space : Finset Ω) (A : I → Ω → Prop)

def left (J : Finset I) := space.filter fun x => ∀ j ∈ J, ¬ A j x
def hits (J : Finset I) (i : I) := (left space A J).filter (A i)

theorem mem_left (J : Finset I) (x : Ω) :
    x ∈ left space A J ↔ x ∈ space ∧ ∀ j ∈ J, ¬ A j x := mem_filter

theorem left_mono {J K : Finset I} (h : J ⊆ K) :
    left space A K ⊆ left space A J := by
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,fun j hj => (mem_filter.mp hx).2 j (h hj)⟩

theorem remove (T J S : Finset I) (he : J = S ∪ T) :
    ((left space A T).card : ℝ) ≤
    (left space A J).card + ∑ i ∈ S, ((hits space A T i).card : ℝ) := by
  have hs : left space A T ⊆ left space A J ∪ S.biUnion (hits space A T) := by
    intro x hx
    by_cases h : ∃ i ∈ S, A i x
    · obtain ⟨i,hi,ha⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,ha⟩⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩)
    intro i hi
    rw [he] at hi
    exact (mem_union.mp hi).elim (fun e a => h ⟨i,e,a⟩) ((mem_filter.mp hx).2 i)
  have he' := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le (s := S) (t := hits space A T)) _))
  exact_mod_cast he'

theorem choice [Fintype I] (hs : space.Nonempty) (N : I → Finset I)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1/4)
    (hn : ∀ i, ∑ j ∈ N i, p j ≤ 1/4)
    (hu : ∀ i T, i ∉ T → Disjoint T (N i) →
      ((hits space A T i).card : ℝ) ≤ p i * (left space A T).card) :
    ∃ x ∈ space, ∀ i, ¬ A i x := by
  have bound (J : Finset I) (i : I) (hi : i ∉ J) :
      ((hits space A J i).card : ℝ) ≤ 2 * p i * (left space A J).card := by
    revert i
    refine Finset.strongInductionOn J ?_
    · intro J ih i hi
      let T := J \ N i
      let S := J ∩ N i
      have hT : T ⊆ J := sdiff_subset
      have hd : Disjoint T (N i) := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
      have he : J = S ∪ T := by ext; simp [S,T]; tauto
      have hj : (left space A T).card ≤ 2 * ((left space A J).card : ℝ) := by
        have hb : (∑ j ∈ S, ((hits space A T j).card : ℝ)) ≤
            2 * (∑ j ∈ S, p j) * (left space A T).card := by
          rw [mul_sum,sum_mul]
          refine sum_le_sum fun j hj => ?_
          have hj' : j ∉ T := fun h => (mem_sdiff.mp h).2 (mem_inter.mp hj).2
          exact ih T ⟨hT,fun hjt => hj' (hjt (mem_inter.mp hj).1)⟩ j hj'
        have hc := (sum_le_sum_of_subset_of_nonneg (show S ⊆ N i from inter_subset_right)
          (fun j _ _ => hp j)).trans (hn i)
        have hx := mul_le_mul_of_nonneg_right hc
          (Nat.cast_nonneg (α := ℝ) (left space A T).card)
        linarith [remove space A T J S he]
      have hf : hits space A J i ⊆ hits space A T i :=
        filter_subset_filter _ (left_mono space A hT)
      apply le_trans (Nat.cast_le.mpr (card_le_card hf))
      have hh := hu i T (fun e => hi (hT e)) hd
      linarith [mul_le_mul_of_nonneg_left hj (hp i)]
  have pos (J : Finset I) : 0 < ((left space A J).card : ℝ) := by
    induction J using Finset.induction_on with
    | empty =>
      simpa [left] using (show (0:ℝ) < space.card by exact_mod_cast card_pos.mpr hs)
    | @insert i J hi ih =>
      have hh := remove space A J (insert i J) {i} (by simp)
      rw [sum_singleton] at hh
      linarith [bound J i hi,mul_le_mul_of_nonneg_right (hp' i) ih.le]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (left space A univ).card by exact_mod_cast pos univ)
  rw [mem_left] at hx
  exact ⟨x,hx.1,fun i => hx.2 i (mem_univ _)⟩

end LinearCycles.Lopsided
end
