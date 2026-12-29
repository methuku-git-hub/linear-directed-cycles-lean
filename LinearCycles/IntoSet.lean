module

public import LinearCycles.SymmetricRoute
public import LinearCycles.Switching

/-! Switching a prescribed image out of a target set bounds probabilities for sampling without replacement. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour.Mix
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}
open Law Tests

def lands (S Z : Finset E) (σ : Perm E) : Prop := ∀ x ∈ Z, σ x ∈ S

def favorable (S Z : Finset E) := univ.filter (lands S Z)

theorem count_step (S Z : Finset E) {x : E} (hx : x ∉ Z) :
    (favorable S (insert x Z)).card * Fintype.card E ≤ (favorable S Z).card * S.card := by
  let B := favorable S (insert x Z)
  let A := favorable S Z
  have sub : B ⊆ A := by
    intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _,fun y hy => (mem_filter.mp hσ).2 y (mem_insert_of_mem hy)⟩
  have h : B.card * (univ \ S).card ≤ (A \ B).card * S.card := by
    rw [← card_product,← card_product]
    apply card_le_card_of_injOn (fun z => (swap (z.1 x) z.2 * z.1,z.1 x))
    · intro z hz
      obtain ⟨hσ,hy⟩ := mem_product.mp hz
      have h' := (mem_filter.mp hσ).2
      have h₀ := (mem_sdiff.mp hy).2
      refine mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,
        h' x (mem_insert_self _ _)⟩
      · intro w hw
        have he := h' w (mem_insert_of_mem hw)
        have hn : z.1 w ≠ z.1 x := fun e => hx (z.1.injective e ▸ hw)
        have hm : z.1 w ≠ z.2 := fun e => h₀ (e ▸ he)
        simpa only [Perm.mul_apply,swap_apply_of_ne_of_ne hn hm] using he
      · intro ht
        have he := (mem_filter.mp ht).2 x (mem_insert_self _ _)
        rw [Perm.mul_apply,swap_apply_left] at he
        exact h₀ he
    intro z _ w _ h
    have h₁ : swap (z.1 x) z.2 * z.1 = swap (w.1 x) w.2 * w.1 := congrArg Prod.fst h
    have h₂ : z.1 x = w.1 x := congrArg Prod.snd h
    have h₃ := DFunLike.congr_fun h₁ x
    rw [Perm.mul_apply,Perm.mul_apply,swap_apply_left,swap_apply_left] at h₃
    rw [h₂,h₃] at h₁
    exact Prod.ext (mul_left_cancel h₁) h₃
  rw [card_sdiff_of_subset (subset_univ S),card_univ,card_sdiff_of_subset sub] at h
  have ha := card_le_card sub
  have hb := card_le_univ S
  change B.card * _ ≤ A.card * _
  zify [ha,hb] at h ⊢
  linarith

theorem one_bound [Nonempty E] (S Z : Finset E) :
    (flat (Perm E)).prob (lands S Z) ≤ (S.card / (Fintype.card E : ℝ)) ^ Z.card := by
  induction Z using Finset.induction_on with
  | empty => rw [card_empty,pow_zero]; exact (prob_range _ _).2
  | @insert x Z hx ih =>
    rw [card_insert_of_notMem hx,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    have hc : ((favorable S (insert x Z)).card : ℝ) * Fintype.card E ≤
        (favorable S Z).card * (S.card : ℝ) := by exact_mod_cast count_step S Z hx
    have hp : (0:ℝ) < Fintype.card E := by positivity
    rw [prob_sum,prob_sum,← sum_filter,← sum_filter]
    simp only [flat,sum_const,nsmul_eq_mul]
    rw [← mul_div_assoc,le_div_iff₀ hp]
    unfold favorable at hc
    simpa only [mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ (Fintype.card (Perm E) : ℝ)⁻¹ by positivity)

end LinearCycles.Tour.Mix
end
