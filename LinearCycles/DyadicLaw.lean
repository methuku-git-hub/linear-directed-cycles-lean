module

public import LinearCycles.IndependentWords

/-! The tag law on any finite selection of dyadic sizes. The unassigned
mass goes to no tag. The upper truncation does not enter the tail bound. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {B : Finset ℕ} {b H : ℕ}

def Lacunary (B : Finset ℕ) := ∀ i ∈ B, ∀ j ∈ B, i < j → 2*i ≤ j

theorem powers_two (h : ∀ i ∈ B, ∃ k : ℕ, i = 2^k) : Lacunary B := by
  intro i hi j hj hij
  obtain ⟨k,rfl⟩ := h i hi
  obtain ⟨l,rfl⟩ := h j hj
  have he : k < l := lt_of_not_ge fun hu => hij.not_ge (Nat.pow_le_pow_right (by decide) hu)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) he

theorem dyadic_sum (hb : 1 ≤ b) (hB : Lacunary B) (hh : 1 ≤ H)
    (hf : ∀ i ∈ B, H ≤ i) : ∑ i ∈ B, 1/(i:ℝ)^b ≤ 2/(H:ℝ)^b := by
  induction B using Finset.strongInductionOn generalizing H with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty]; positivity
    obtain ⟨i,hi,hm⟩ := exists_min_image B id hne
    change ∀ j ∈ B, i ≤ j at hm
    have hu := hf i hi
    have he := ih (B.erase i) (erase_ssubset hi)
      (fun j hj k hk => hB j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
      (by omega : 1 ≤ 2*i) (fun j hj => hB i hi j (mem_of_mem_erase hj)
        (lt_of_le_of_ne (hm j (mem_of_mem_erase hj)) (mem_erase.mp hj).1.symm))
    have h₁ : 0 < (H:ℝ) := by exact_mod_cast hh
    have h₂ : (H:ℝ) ≤ i := by exact_mod_cast hu
    have h₃ := h₁.trans_le h₂
    have hp : 2 / ((↑(2*i:ℕ) : ℝ)^b) ≤ 1/(i:ℝ)^b := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow,one_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_self_pow₀ (by norm_num) (by omega)
    rw [← add_sum_erase _ _ hi]
    refine le_trans (add_le_add_right (he.trans hp) _) ?_
    rw [← add_div,one_add_one_eq_two]
    gcongr

def markMass (B : Finset ℕ) (b : ℕ) := ∑ i ∈ B, 1/(i:ℝ)^b

def marks (B : Finset ℕ) (b : ℕ) (h : markMass B b ≤ 1) : Law (Option B) where
  mass i := match i with
    | none => 1 - markMass B b
    | some j => 1 / (j.val:ℝ)^b
  nonneg i := by cases i; exact sub_nonneg.mpr h; dsimp; positivity
  norm := by
    rw [Fintype.sum_option]
    change 1 - markMass B b + (∑ i : B, 1/(i.val:ℝ)^b) = 1
    have he : ∑ i : B, 1/(i.val:ℝ)^b = markMass B b :=
      sum_finset_coe (fun i : ℕ => 1/(i:ℝ)^b) B
    rw [he,sub_add_cancel]

theorem mark_mass (hb : 1 ≤ b) (hB : Lacunary B) (hf : ∀ i ∈ B, 2 ≤ i) :
    markMass B b ≤ 1 := by
  refine (dyadic_sum hb hB (by decide) hf).trans ?_
  push_cast
  rw [div_le_iff₀ (by positivity),one_mul]
  exact le_self_pow₀ (by norm_num) (by omega)

end LinearCycles.Intervals
end
