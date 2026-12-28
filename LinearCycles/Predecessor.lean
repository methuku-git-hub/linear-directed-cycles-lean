module

public import LinearCycles.PredecessorCount

/-! At most a bounded number of positions of substantial weight lack a suitable earlier score. This is deterministic, before taking the expectation in the walk. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

variable {h T : ℕ} {b : ℝ} {S : Finset ℕ}

def prior (U : ℕ → ℝ) (h T : ℕ) (b : ℝ) (i : ℕ) :=
  ∃ j : ℕ, j+h ≤ i ∧ i < j+T ∧ U j ≤ U i + b

def exceptions (U : ℕ → ℝ) (L h T : ℕ) (b : ℝ) :=
  (range (L+1)).filter fun i => U i ≤ suffixMin U L i+b ∧ ¬prior U h T b i

theorem few_exceptions (U : ℕ → ℝ) (L : ℕ) (b : ℝ) (hh : 0 < h) (ht : 0 < T) :
    (exceptions U L h T b).card ≤ (L/T+1)*h := by
  refine exception_count ht hh (filter_subset _ _) ?_
  intro i hi j hj h₁ h₂
  obtain ⟨_,hne,_⟩ := mem_filter.mp hi
  obtain ⟨hl,_,hno⟩ := mem_filter.mp hj
  exact hno ⟨i,h₁,h₂,hne.trans (add_le_add_left
    ((suffix_mono U (by omega : i ≤ j) (Nat.le_of_lt_succ (mem_range.mp hl))).trans
      (suffix_le U L j)) _)⟩

theorem prior_cost (U : ℕ → ℝ) (L : ℕ) (b : ℝ) (hh : 0 < h) (ht : 0 < T) (hd : 0 < d) :
    (∑ i ∈ range (L+1), weight U L d i * (if prior U h T b i then 0 else 1)) ≤
      ((L/T+1:ℕ):ℝ)*h+((L:ℝ)+1)*exp (-(b/d)) := by
  let S := exceptions U L h T b
  calc
    _ ≤ ∑ i ∈ range (L+1), ((if i ∈ S then (1:ℝ) else 0)+exp (-(b/d))) := by
      apply sum_le_sum
      intro i hi
      by_cases he : prior U h T b i
      · simp only [he,ite_true,mul_zero]
        split <;> positivity
      rw [ite_eq_right he,mul_one]
      by_cases hn : U i ≤ suffixMin U L i+b
      · have hs : i ∈ S := mem_filter.mpr ⟨hi,hn,he⟩
        rw [ite_eq_left hs]
        exact (weight_le _ _ _ hd).trans (le_add_of_nonneg_right (exp_pos _).le)
      split
      all_goals
        refine le_trans (b := exp (-(b/d))) ?_ (by linarith)
        rw [weight,exp_le_exp,← neg_div]
        exact div_le_div_of_nonneg_right (by linarith) hd.le
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
        mul_one,Nat.cast_add,Nat.cast_one]
      gcongr
      have hs : (range (L+1)).filter (· ∈ S) ⊆ S := fun _ hi => (mem_filter.mp hi).2
      exact_mod_cast (card_le_card hs).trans (few_exceptions U L b hh ht)

end LinearCycles.Cuts
end
