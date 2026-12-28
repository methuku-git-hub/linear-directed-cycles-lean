module

public import LinearCycles.Location

/-! Both lists of a label, with a lower bound on their combined weight. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Region
open Finset DirectedCycles
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {r : ℕ}
open Kernel
variable {Z S P : Finset V} {W : Kernel V} {B : ℝ} {z : V → ℝ}
variable {D : Record.Decoder V} {L : ℝ} {F : ℕ} {A : Label V F} {i j : V}

def both (X : Digraph V) (r : ℕ) (D : Record.Decoder V) (L : ℝ)
    (Z : Finset V) (A : Label V F) (i j : V) :=
  side X r D L Z A True i j ∨ side X r D L Z A False i j

theorem in_lists (h : Valid X r D L Z A S z) (hg : Span X (6*r) W)
    (hi : i ∈ Z) (hj : j ∈ Z) (hw : W i j ≠ 0) :
    both X r D L Z A i j ↔ Near X (10*r) A.atSet i ∧ ¬(i ∈ S ↔ j ∈ S) := by
  rw [both,recovers_side h i j hi hj (hg.under _ _ hw),
    recovers_side h i j hi hj (hg.under _ _ hw)]
  tauto

omit [Fintype V] in
theorem cost_mono (hw : ∀ i j, 0 ≤ W i j)
    {H G : V → V → Prop}
    (h : ∀ i ∈ Z, ∀ j ∈ Z, W i j ≠ 0 → H i j → G i j) :
    portion H Z W ≤ portion G Z W := by
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  by_cases he : W i j = 0
  · simp [he]
  by_cases ha : H i j
  · rw [ite_eq_left ha,ite_eq_left (h i hi j hj he ha)]
  rw [ite_eq_right ha]
  split <;> simp [hw]

omit [Fintype V] in
theorem exception_cost (hw : ∀ i j, 0 ≤ W i j) :
    ((exceptional P Z S W B).card : ℝ) * (B/1000) ≤ portion (fragment X r S P) Z W := by
  have hz : exceptional P Z S W B ⊆ Z := fun _ ha => (mem_filter.mp ha).2.1
  rw [← nsmul_eq_mul,← sum_const,portion]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hz ?_)
  · intro i hi
    obtain ⟨hp,_,he⟩ := mem_filter.mp hi
    refine he.trans (sum_le_sum fun j _ => ?_)
    have hn : Near X (8*r) P i := .of_mem hp
    unfold fragment crossing
    split_ifs <;> first | exact le_rfl | tauto
  · intro i _ _
    exact sum_nonneg fun j _ => by split <;> simp [hw]

theorem label_cost {c : ℝ} (hc : 0 ≤ c) (hb : 0 < B) (hw : ∀ i j, 0 ≤ W i j)
    (C : Record.Code V F)
    (hs : ((Record.sites C).card : ℝ) ≤ c * portion (fragment X r S P) Z W)
    (hA : A = attach P Z S W B z C) (h : Valid X r D L Z A S z) (ha : Carries X r P A)
    (hg : Span X (6*r) W) :
    (A.atSet.card : ℝ) ≤ (c + 1000/B) * portion (both X r D L Z A) Z W := by
  have hf : portion (fragment X r S P) Z W ≤ portion (both X r D L Z A) Z W := by
    refine cost_mono hw fun i hi j hj hne he => (in_lists h hg hi hj hne).mpr ?_
    exact ⟨he.1.via ha.out (by omega),he.2⟩
  have hu : (A.atSet.card : ℝ) ≤ (Record.sites C).card + ((exceptional P Z S W B).card : ℝ) := by
    rw [hA]; exact_mod_cast card_union_le (Record.sites C) (exceptional P Z S W B)
  have hx : ((exceptional P Z S W B).card : ℝ) ≤
      1000/B * portion (fragment X r S P) Z W := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    linarith [exception_cost (X := X) (r := r) (P := P) (Z := Z) (S := S) (B := B) hw]
  refine hu.trans ((add_le_add hs hx).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

end LinearCycles.Region
end
