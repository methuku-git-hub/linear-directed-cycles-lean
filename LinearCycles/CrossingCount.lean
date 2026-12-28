module

public import LinearCycles.WordPartition

/-! At most l crossing intervals have length l. The first coordinate
of the code records length and the second the offset of the split. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {k n : ℕ}

theorem count (r : ℕ → ℝ) (hr : ∀ l, 0 ≤ r l) (k n : ℕ) :
    ∑ i ∈ crossing 0 k n, r (rank i) ≤ ∑ l ∈ Icc 2 n, l * r l := by
  let enc (i : Index) := (rank i,k-i.1-1)
  let C := (Icc 2 n).sigma (fun l => range l)
  let lift (i : Index) : (Σ _ : ℕ, ℕ) := ⟨(enc i).1,(enc i).2⟩
  have he : Set.InjOn lift ↑(crossing 0 k n) := by
    intro i hi j hj hx
    have ha := mem_crossing.mp hi
    have hb := mem_crossing.mp hj
    have h₁ : i.2 - i.1 = j.2 - j.1 := congrArg Sigma.fst hx
    have h₂ : k-i.1-1 = k-j.1-1 := congrArg (fun z : (Σ _ : ℕ, ℕ) => z.2) hx
    exact Prod.ext (by omega) (by omega)
  have hsub : (crossing 0 k n).image lift ⊆ C := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have h := mem_crossing.mp hi
    simp only [C,mem_sigma,lift,enc,rank,mem_Icc,mem_range]
    omega
  calc
    _ = ∑ z ∈ (crossing 0 k n).image lift, r z.1 :=
      (sum_image (f := fun z : (Σ _ : ℕ, ℕ) => r z.1) he).symm
    _ ≤ ∑ z ∈ C, r z.1 := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hr _
    _ = _ := by simp [C,sum_sigma]

variable {A : Type} [Fintype A] (P : Law A) {f : List A → ℝ} {ε : ℝ}

theorem total_zero (f : List A → ℝ) : total P f 0 = 1 := by
  have he : inside 0 0 = ∅ := by ext i; simp only [mem_inside,notMem_empty,iff_false]; omega
  rw [total,← avg_const P 0 1]
  apply avg_congr
  intro x hx
  rw [weight,hx,mass,he,prod_empty]

def Joined (P : Law A) (f : List A → ℝ) (ε : ℝ) (n : ℕ) :=
  ∀ k ≤ n, (1-ε) * total P f k * total P f (n-k) ≤ total P f n

def Paid (P : Law A) (f : List A → ℝ) (r : ℕ → ℝ) (n : ℕ) :=
  ∀ k, 0 < k → k < n → cost P f n ≤ r n * total P f k * total P f (n-k)

theorem isolate (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (he : ε ≤ 1/2) (h : Joined P f ε n) (hk : k ≤ n) :
    total P f k * total P f (n-k) ≤ 2 * total P f n := by
  have hu := mul_le_mul_of_nonneg_right he (mul_nonneg
    (total_nonneg P hf k) (total_nonneg P hf (n-k)))
  linarith [h k hk]

end LinearCycles.Intervals
end
