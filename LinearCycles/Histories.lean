module

public import LinearCycles.Windows
public import LinearCycles.Transport

/-! Connecting successive independent disclosures to conditional kernels. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

theorem balance (S : Finset ι) (x y : ∀ i, Ω i) :
    (independent P).mass x * (reveal P S x).mass y =
    (independent P).mass y * (reveal P S y).mass x := by
  simp only [reveal,independent,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · by_cases he : x i = y i
    · simp [freeze,hi,point,he]
    simp [freeze,hi,point,he,Ne.symm he]
  simp [freeze,hi,mul_comm]

theorem total_mean (S : Finset ι) (f : (∀ i, Ω i) → ℝ) :
    (independent P).mean (fun x => (reveal P S x).mean f) = (independent P).mean f := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [← mul_assoc,balance P S _ y]
  rw [← Finset.sum_mul,← Finset.mul_sum,Law.norm,mul_one]

theorem test_depends (H : ∀ i, Ω i → Prop) (w : ℝ) (f : (∀ i, Ω i) → ℝ)
    (S : Finset ι) : Depends S (test P H w f S) := by
  intro x y he
  have h : freeze P S x = freeze P S y := by
    funext i
    by_cases hi : i ∈ S
    · simp [freeze,hi,he i hi]
    simp [freeze,hi]
  unfold test reveal
  rw [h]

theorem restrict_mean (S : Finset ι) (j : ι) (hj : j ∉ S) (x : ∀ i, Ω i)
    (f : (∀ i, Ω i) → ℝ) (hd : Depends (insert j S) f) :
    (reveal P S x).mean f = (P j).mean (fun a => f (Function.update x j a)) := by
  rw [← tower P S x j hj]
  apply Law.congr
  exact fun _ _ => reveal_known _ _ _ hd (Subset.refl _)

variable (J : ℕ → ι)
def past (k : ℕ) := (range k).image J

omit [Fintype ι] in
theorem past_mono {k j : ℕ} (hk : k ≤ j) : past J k ⊆ past J j :=
  image_mono J (range_mono hk)

omit [Fintype ι] in
theorem past_succ (k : ℕ) : past J (k+1) = insert (J k) (past J k) := by
  rw [past,past,range_add_one,image_insert]

omit [Fintype ι] in
theorem fresh {n : ℕ} (hj : Set.InjOn J ↑(range n)) (j : ℕ) (h : j < n) :
    J j ∉ past J j := by
  intro hm
  obtain ⟨k,hk,e⟩ := mem_image.mp hm
  have hk' := mem_range.mp hk
  exact (Nat.ne_of_lt hk') (hj (mem_range.mpr (hk'.trans h)) (mem_range.mpr h) e)

omit [Fintype ι] in
theorem past_budget {n : ℕ} (hj : Set.InjOn J ↑(range n)) (I : Finset ι) :
    (∑ j ∈ range n, if J j ∈ I then (1:ℝ) else 0) ≤ I.card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h₀ : ((range n).filter fun j => J j ∈ I).image J ⊆ I := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hk).2
  have he := card_le_card h₀
  rw [card_image_of_injOn (hj.mono (show ↑((range n).filter fun j => J j ∈ I) ⊆
    (↑(range n) : Set ℕ) from fun _ h => (mem_filter.mp h).1))] at he
  exact_mod_cast he

omit [Fintype ι] in
theorem weight_budget {n : ℕ} (hj : Set.InjOn J ↑(range n)) (I : Finset ι)
    (H : ∀ i, Ω i → Prop) :
    (∑ j ∈ range n, ((if J j ∈ I then 1 else 0) + q P H (J j))) ≤
      I.card + ∑ i ∈ past J n, q P H i := by
  rw [sum_add_distrib,past,Finset.sum_image hj]
  exact add_le_add (past_budget J hj I) le_rfl

end LinearCycles.Law
end
