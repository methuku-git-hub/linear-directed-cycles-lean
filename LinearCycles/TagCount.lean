module

public import LinearCycles.SafeTags
public import LinearCycles.TagTail

/-! A deterministic bound on the number of large tags. Partition the
boundaries into consecutive blocks of length H raised to the tenth power. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} {B : Finset ℕ} {tag : A → ℕ} {x : List A} {H a b i j k : ℕ}

def indices (tag : A → ℕ) (x : List A) (H : ℕ) :=
  (range (x.length-1)).filter (fun i => H ≤ atTag tag x i)

theorem two_tags (h : Safe B tag x) (hh : 0 < H) (hH : H ∈ B)
    (S : Finset ℕ) (hs : S ⊆ indices tag x H) (hd : ∀ i ∈ S, ∀ k ∈ S, k-i ≤ H^10) :
    S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with e|hne
  · simp [e]
  obtain ⟨i,hi,hmin⟩ := exists_min_image S id hne
  obtain ⟨k,hk,hmax⟩ := exists_max_image S id hne
  have hu : S ⊆ {i,k} := by
    intro j hj
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    have h₁ : i < j := lt_of_le_of_ne (hmin j hj) (Ne.symm hn.1)
    have h₂ : j < k := lt_of_le_of_ne (hmax j hj) hn.2
    have ht (u) (hu : u ∈ S) := mem_filter.mp (hs hu)
    exact no_triple h hh hH h₁ h₂ (mem_range.mp (ht k hk).1) (hd i hi k hk)
      (ht i hi).2 (ht j hj).2 (ht k hk).2
  exact (card_le_card hu).trans card_le_two

theorem tag_count (h : Safe B tag x) (hh : 0 < H) (hH : H ∈ B) :
    (indices tag x H).card ≤ 2*(x.length/H^10+1) := by
  let d := H^10
  have hp : 0 < d := by unfold d; positivity
  have he : ∀ j ∈ indices tag x H, j/d ∈ range (x.length/d+1) := by
    intro j hj
    have hu := mem_range.mp (mem_filter.mp hj).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  rw [← card_range (x.length/H^10+1)]
  refine card_le_mul_card_image_of_maps_to (f := fun j => j/d) he 2 ?_
  intro l _
  apply two_tags h hh hH _ (filter_subset _ _)
  intro i hi k hk
  have ha := Nat.div_mul_le_self i d
  have hb := Nat.lt_div_mul_add (a := k) hp
  rw [(mem_filter.mp hi).2] at ha
  rw [(mem_filter.mp hk).2] at hb
  change k-i ≤ d
  omega

theorem per_size (h : Safe B tag x) (hh : 0 < H) (hH : H ∈ B) :
    ∑ i ∈ range (x.length-1), (if atTag tag x i = H then (H:ℝ) else 0) ≤
      2*(H:ℝ) + 2*x.length * (1/(H:ℝ)^9) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hu : (range (x.length-1)).filter (fun i => atTag tag x i = H) ⊆ indices tag x H :=
    fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.ge⟩
  have hm := (card_le_card hu).trans (tag_count h hh hH)
  have hp : 0 < (H:ℝ) := by exact_mod_cast hh
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr hm
  push_cast at h₁
  have he : (↑(x.length/H^10) : ℝ) ≤ x.length / (H:ℝ)^10 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self x.length (H^10)
  refine (mul_le_mul_of_nonneg_right h₁ hp.le).trans ?_
  refine le_trans (b := 2*((x.length:ℝ)/(H:ℝ)^10+1)*H) (by gcongr) ?_
  field_simp; linarith

end LinearCycles.Intervals
end
