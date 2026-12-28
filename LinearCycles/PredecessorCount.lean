module

public import LinearCycles.CutLaw

/-! Count the exceptional indices by their block number and residue. In each block there is at most one exception in a given residue class. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

variable {h T : ℕ} {b : ℝ} {S : Finset ℕ}

theorem residue_gap (hi : i < j) (he : i%h = j%h) : i+h ≤ j := by
  have h₁ := Nat.mod_add_div i h
  have h₂ := Nat.mod_add_div j h
  have hc : i/h < j/h := by
    by_contra! hn
    have := Nat.mul_le_mul_left h hn
    omega
  have := Nat.mul_le_mul_left h hc
  rw [Nat.mul_succ] at this
  omega

theorem block_gap (ht : 0 < T) (he : i/T = j/T) : j < i+T := by
  have h₁ := Nat.mod_add_div i T
  have h₂ := Nat.mod_add_div j T
  rw [he] at h₁
  have := Nat.mod_lt j ht
  omega

theorem exception_count (ht : 0 < T) (hh : 0 < h) (hl : S ⊆ range (L+1))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i+h ≤ j → j < i+T → False) :
    S.card ≤ (L/T+1)*h := by
  let f := fun i => (i/T,i%h)
  have hf (i) (hi : i ∈ S) (j) (hj : j ∈ S) (he : f i = f j) : ¬ i < j :=
    fun hij => hs i hi j hj (residue_gap hij (congrArg Prod.snd he))
      (block_gap ht (congrArg Prod.fst he))
  have hin : Set.InjOn f S :=
    fun i hi j hj he => le_antisymm (le_of_not_gt (hf j hj i hi he.symm))
      (le_of_not_gt (hf i hi j hj he))
  rw [← card_image_of_injOn hin,← card_range (L/T+1),← card_range h,← card_product]
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hi' := Nat.le_of_lt_succ (mem_range.mp (hl hi))
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi')),
    mem_range.mpr (Nat.mod_lt i hh)⟩

end LinearCycles.Cuts
end
