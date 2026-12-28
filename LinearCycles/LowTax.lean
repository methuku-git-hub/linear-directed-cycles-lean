module

public import LinearCycles.CleanThird

/-! A quantitative form of the three-interval argument. All three windows
have the same prescribed length, and are strictly shorter than the full word. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals
open DirectedCycles Finset
open scoped Classical

variable {A : Type} {B : Finset ℕ} {tag : A → ℕ} {x : List A} {H a b i j k : ℕ}
variable {α : ℝ}

theorem tall_tag {n l : ℕ} (hn : 0 < n) (ha : 0 < α) (hs : 10000 ≤ α^2*n)
    (hl : α*n/100 ≤ l) : n ≤ l^10 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : (n:ℝ) ≤ (l:ℝ)^2 := by
    have hu := mul_le_mul_of_nonneg_right hs hp.le
    nlinarith [pow_le_pow_left₀ (by positivity) hl 2]
  have hm : n ≤ l^2 := by exact_mod_cast hh
  have hm' : 1 ≤ l := by
    by_contra! h
    have : l = 0 := by omega
    simp [this] at hm
    omega
  exact hm.trans (Nat.pow_le_pow_right hm' (by decide))

theorem low_tax (h : Safe B tag x) (hc : ∀ a, tag a = 0 ∨ tag a ∈ B)
    (hB : Lacunary B) (hH : 0 < H) (h₀ : ∀ i ∈ B, H ≤ i)
    (ha : 0 < α) (hs : 10000 ≤ α^2*x.length)
    (hh : 400 ≤ α*(H:ℝ)^9) {m : ℕ} (hm : 3*m ≤ x.length) (hn : 0 < x.length) :
    ∃ d ∈ ({0,m,2*m} : Finset ℕ),
      taxSum tag (part x d (d+m)) ≤ α*x.length/20 := by
  have hx : 0 < (x.length:ℝ) := by exact_mod_cast hn
  have hp : 0 < (H:ℝ) := by exact_mod_cast hH
  obtain ⟨d,hd,ht⟩ := clean_third h hc (by positivity : 0 < α*x.length/100)
    (fun _ hl => tall_tag hn ha hs hl) hm
  have hu : d+m ≤ x.length := by
    simp only [mem_insert,mem_singleton] at hd
    omega
  refine ⟨d,hd,?_⟩
  have he := total_tax (safe_sub h (by omega : d ≤ d+m) hu) hB hH h₀
    (fun _ _ => tag_in hc) (by positivity) ht
  rw [part_length _ _ hu,Nat.add_sub_cancel_left] at he
  have hm' : (m:ℝ) ≤ x.length := by exact_mod_cast (show m ≤ x.length by omega)
  have hv : 4*(m:ℝ)/(H:ℝ)^9 ≤ α*x.length/100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hh hx.le]
  linarith

end LinearCycles.Intervals
end
