module

public import LinearCycles.Histories

/-! A complete disclosure order on a disjoint sum exposes the entire right summand first. Every prefix consists only of right coordinates or already includes all of them. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def rightBlock (J : ℕ → A ⊕ B) :=
  ∀ j, (∀ i ∈ past J j, ∃ b, i = Sum.inr b) ∨ (∀ b, Sum.inr b ∈ past J j)

theorem right_first (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] : ∃ J : ℕ → A ⊕ B,
      past J (Fintype.card (A ⊕ B)) = univ ∧
      Set.InjOn J ↑(range (Fintype.card (A ⊕ B))) ∧ rightBlock J := by
  let a := (Fintype.equivFin A).symm
  let b := (Fintype.equivFin B).symm
  let J (i : ℕ) : A ⊕ B :=
    if h : i < Fintype.card B then .inr (b ⟨i,h⟩)
    else if h' : i - Fintype.card B < Fintype.card A then .inl (a ⟨i - Fintype.card B,h'⟩)
    else .inl (Classical.arbitrary A)
  have hr (k : Fin (Fintype.card B)) : J k.val = .inr (b k) := by simp [J,k.isLt]
  have hl (k : Fin (Fintype.card A)) : J (Fintype.card B+k.val) = .inl (a k) := by
    simp [J,k.isLt]
  refine ⟨J,?_,?_,?_⟩
  · apply eq_univ_of_forall
    rintro (x|y)
    · obtain ⟨k,rfl⟩ := a.surjective x
      exact mem_image.mpr ⟨_,mem_range.mpr (by rw [Fintype.card_sum]; omega),hl k⟩
    obtain ⟨k,rfl⟩ := b.surjective y
    exact mem_image.mpr ⟨_,mem_range.mpr (by rw [Fintype.card_sum]; omega),hr k⟩
  · intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rw [Fintype.card_sum] at hi' hj'
    dsimp only [J] at he
    split at he <;> split at he
    · exact congrArg Fin.val (b.injective (Sum.inr.inj he))
    · split at he <;> contradiction
    · split at he <;> [contradiction; skip]
      split at he <;> [skip; omega]
      have hh := congrArg Fin.val (a.injective (Sum.inl.inj he))
      dsimp only at hh
      omega
    omega
  intro j
  rcases le_total j (Fintype.card B) with h|h
  · left
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact ⟨_,hr ⟨k,(mem_range.mp hk).trans_le h⟩⟩
  right
  intro y
  obtain ⟨k,rfl⟩ := b.surjective y
  exact mem_image.mpr ⟨_,mem_range.mpr (k.isLt.trans_le h),hr k⟩

end LinearCycles.Law
end
