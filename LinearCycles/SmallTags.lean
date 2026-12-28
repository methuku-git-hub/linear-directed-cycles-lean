module

public import LinearCycles.TagCount

/-! A word with no tags of size at least t pays at most four times t
plus a small term proportional to its length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} {B : Finset ℕ} {tag : A → ℕ} {x : List A} {H a b i j k : ℕ}
variable {t : ℝ}

theorem dyadic_sizes (hB : Lacunary B) (ht : 0 ≤ t) (hh : ∀ i ∈ B, (i:ℝ) ≤ t) :
    ∑ i ∈ B, (i:ℝ) ≤ 2*t := by
  induction B using Finset.strongInductionOn generalizing t with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hne
    · simp [ht]
    obtain ⟨a,ha,hm⟩ := exists_max_image B id hne
    have hu := ih (B.erase a) (erase_ssubset ha)
      (fun i hi j hj => hB i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
      (by positivity : 0 ≤ (a:ℝ)/2)
      (fun i hi => by
        obtain ⟨he,h⟩ := mem_erase.mp hi
        have hv := hB i h a ha (lt_of_le_of_ne (hm i h) he)
        apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        rw [mul_comm]; exact_mod_cast hv)
    rw [← add_sum_erase _ _ ha]
    linarith [hh a ha]

theorem total_tax (h : Safe B tag x) (hB : Lacunary B) (hH : 0 < H)
    (h₀ : ∀ i ∈ B, H ≤ i) (hc : ∀ i < x.length-1, atTag tag x i = 0 ∨ atTag tag x i ∈ B)
    (ht : 0 ≤ t) (hl : ∀ i < x.length-1, (atTag tag x i : ℝ) < t) :
    taxSum tag x ≤ 4*t + 4*x.length/(H:ℝ)^9 := by
  let S := B.filter fun i : ℕ => (i:ℝ) < t
  have hs : Lacunary S := fun i hi j hj => hB i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  have hm : ∀ i ∈ S, H ≤ i := fun i hi => h₀ i (mem_filter.mp hi).1
  have he : taxSum tag x = ∑ i ∈ range (x.length-1), ∑ j ∈ S,
      if atTag tag x i = j then (j:ℝ) else 0 := by
    apply sum_congr rfl
    intro i hi
    rw [sum_ite_eq]
    rcases hc i (mem_range.mp hi) with e|e
    · simp [e]
    rw [ite_eq_left (show atTag tag x i ∈ S from mem_filter.mpr ⟨e,hl i (mem_range.mp hi)⟩)]
  rw [he,sum_comm]
  refine (sum_le_sum fun j hj => per_size h (hH.trans_le (hm j hj))
    (mem_filter.mp hj).1).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hu := dyadic_sizes hs ht (fun _ hi => (mem_filter.mp hi).2.le)
  have hv := dyadic_sum (by decide : 1 ≤ 9) hs hH hm
  rw [div_eq_mul_one_div (4*(x.length:ℝ))]
  rw [show (2:ℝ)/(H:ℝ)^9 = 2*(1/(H:ℝ)^9) by ring] at hv
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) x.length)]

end LinearCycles.Intervals
end
