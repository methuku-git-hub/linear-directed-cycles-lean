module

public import LinearCycles.SmallTags

/-! Among three predetermined subintervals one has no large internal tag.
Only three alternatives need to be charged in the endpoint bound. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} {B : Finset ℕ} {tag : A → ℕ} {x : List A} {H a b i j k : ℕ}

theorem threshold_tags (h : Safe B tag x) (h₀ : ∀ a, tag a = 0 ∨ tag a ∈ B)
    {t : ℝ} (ht : 0 < t) (hn : ∀ l : ℕ, t ≤ l → x.length ≤ l^10)
    (hij : i < j) (hjk : j < k) (hk : k < x.length-1)
    (h₁ : t ≤ atTag tag x i) (h₂ : t ≤ atTag tag x j) (h₃ : t ≤ atTag tag x k) : False := by
  let S := B.filter fun l : ℕ => t ≤ (l:ℝ)
  have hs (u) (hu : t ≤ atTag tag x u) : atTag tag x u ∈ S := by
    rcases tag_in (x := x) (a := u) h₀ with he|he
    · rw [he,Nat.cast_zero] at hu; linarith
    exact mem_filter.mpr ⟨he,hu⟩
  obtain ⟨l,hl,hm⟩ := exists_min_image S id ⟨_,hs _ h₁⟩
  have hh := mem_filter.mp hl
  have hp : 0 < l := Nat.cast_pos.mp (ht.trans_le hh.2)
  have ha := hn l hh.2
  exact no_triple h hp hh.1 hij hjk hk (by omega) (hm _ (hs _ h₁))
    (hm _ (hs _ h₂)) (hm _ (hs _ h₃))

theorem clean_third (h : Safe B tag x) (h₀ : ∀ a, tag a = 0 ∨ tag a ∈ B)
    {t : ℝ} (ht : 0 < t) (hn : ∀ l : ℕ, t ≤ l → x.length ≤ l^10)
    {m : ℕ} (hm : 3*m ≤ x.length) :
    ∃ d ∈ ({0,m,2*m} : Finset ℕ),
      ∀ i < (part x d (d+m)).length-1, (atTag tag (part x d (d+m)) i : ℝ) < t := by
  by_contra! he
  obtain ⟨i,hi,hu⟩ := he 0 (by simp)
  obtain ⟨j,hj,hv⟩ := he m (by simp)
  obtain ⟨k,hk,hw⟩ := he (2*m) (by simp)
  rw [part_length _ _ (by omega)] at hi hj hk
  rw [tag_part (by omega) (by omega)] at hu hv hw
  exact threshold_tags h h₀ ht hn (by omega : 0+i < m+j) (by omega : m+j < 2*m+k)
    (by omega) hu hv hw

end LinearCycles.Intervals
end
