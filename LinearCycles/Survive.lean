module

public import LinearCycles.ListEvent

/-! Passing from the sampled counts to the surviving counts. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Allocation
open Finset Real Law
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J] {Ω : J → Type} [∀ a, Fintype (Ω a)]
  (P : ∀ a, Law (Ω a)) (C : Bool → ∀ a, Ω a → Prop) (M : Finset J)
variable {I : Type} [Fintype I] (U : I → Finset J) (b : I → (∀ j, Ω j) → ℝ)

def kept (x : ∀ a, Ω a) (a : I → ℝ) (d : Bool) :=
  (observed (C d) M x).filter fun j => through U a j < 1

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (Ω j)] in
theorem loss (x : ∀ j, Ω j) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (d : Bool) :
    ((observed (C d) M x).card : ℝ) ≤ ((kept C M U x a d).card : ℝ) +
      ∑ j ∈ M, through U a j := by
  let E := observed (C d) M x
  have he : E ⊆ M := filter_subset _ _
  have hs := sum_le_sum_of_subset_of_nonneg he
    (f := through U a) (fun j _ _ => sum_nonneg (fun i _ => ha i))
  apply le_trans _ (add_le_add (le_refl _) hs)
  unfold kept
  rw [← nsmul_one (A := ℝ) (E.card),← sum_const,
    ← nsmul_one (A := ℝ) ((E.filter fun j => through U a j < 1).card),← sum_const,
    sum_filter,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun i _ => ha i)
  next h => rw [zero_add]; exact le_of_not_gt h

theorem after (hm : ∀ i, (U i).card ≤ 4)
    {x : ∀ j, Ω j} {T : ℝ} (hf : ¬failure P C M U b T x)
    {a : I → ℝ} (ha : Feasible U (fun i => b i x) a) (d : Bool) :
    |((kept C M U x a d).card : ℝ) - expected P (C d) M| ≤ T/20 := by
  have hx : (∑ j ∈ M, through U a j) < T/100 := by
    by_contra! h
    apply hf
    right
    have hr (j) : 0 ≤ member M j := by unfold member; split <;> norm_num
    have ht (j) : member M j ≤ 1 := by unfold member; split <;> norm_num
    have he := risk_of_feasible U b (member M) hr (by norm_num : (0:ℝ) < 4)
      (by norm_num : (0:ℝ) < 1) (fun i => by exact_mod_cast hm i) ht ha
      (show T/100 ≤ ∑ j, member M j * through U a j by rwa [member_sum])
    norm_num at he
    exact he
  have hd : ¬inaccurate P C M T d x := by
    cases d
    · exact fun h => hf (Or.inl (Or.inl h))
    exact fun h => hf (Or.inl (Or.inr h))
  unfold inaccurate at hd
  have h₁ := abs_le.mp (le_of_not_gt hd)
  have h₂ : ((kept C M U x a d).card : ℝ) ≤ (observed (C d) M x).card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  rw [abs_le]
  constructor <;> linarith [loss C M U x a ha.pos d]

end LinearCycles.Allocation
end
