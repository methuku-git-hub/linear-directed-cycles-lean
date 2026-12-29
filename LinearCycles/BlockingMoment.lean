module

public import LinearCycles.IndependentLoad

/-! A moment estimate that allows repeated blockers. At each expansion, coordinates already exposed cost at most b each. Unexposed ones pay their actual means. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

variable (P : ∀ i, Law (Ω i)) (f : ∀ i, Ω i → ℝ)
  (hf : ∀ i a, 0 ≤ f i a) (hb : ∀ i a, f i a ≤ b) (hb₀ : 0 ≤ b)
  (hμ : averageLoad P f ≤ μ) (hr : μ + k*b ≤ r) (hr₀ : 0 ≤ r)
  {S : Finset I} {g : (∀ i, Ω i) → ℝ}

include hf hb hb₀ hμ hr

theorem weighted_one (hs : S.card ≤ k) (hg : Depends S g) (hn : ∀ x, 0 ≤ g x) :
    (independent P).mean (fun x => g x * totalLoad f x) ≤ (independent P).mean g * r := by
  have hp := (independent P).ge_zero hn
  simp only [totalLoad,Finset.mul_sum,Law.sum]
  have hi (j : I) :
      (independent P).mean (fun x => g x * f j (x j)) ≤
        (independent P).mean g * ((P j).mean (f j) + if j ∈ S then b else 0) := by
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left ((P j).ge_zero (hf j))) hp)
      rw [← Law.scale_right]
      exact Law.mono _ fun x => mul_le_mul_of_nonneg_left (hb _ _) (hn x)
    rw [ite_eq_right hj,add_zero]
    have hd : Depends (Ω := Ω) {j} (fun x => f j (x j)) := by
      intro x y h
      exact congrArg (f j) (h _ (mem_singleton_self _))
    rw [independent_mul P S hg hd (by simp [hj]),coordinate_mean]
  refine le_trans (sum_le_sum fun j _ => hi j) ?_
  rw [← Finset.mul_sum,sum_add_distrib,← sum_filter,show univ.filter (· ∈ S) = S by ext; simp,
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left ((add_le_add hμ
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hb₀)).trans hr) hp

include hr₀

theorem weighted_power (hs : S.card + n ≤ k) (hg : Depends S g) (hn : ∀ x, 0 ≤ g x) :
    (independent P).mean (fun x => g x * (totalLoad f x)^n) ≤ (independent P).mean g * r^n := by
  induction n generalizing S g with
  | zero => simp
  | succ n ih =>
    have hi (j : I) :
        (independent P).mean (fun x => g x * f j (x j) * (totalLoad f x)^n) ≤
          (independent P).mean (fun x => g x * f j (x j)) * r^n := by
      apply ih (S := insert j S)
      · have := card_insert_le j S
        omega
      · intro x y he
        exact congrArg₂ (· * ·) (hg x y (fun i hi => he i (mem_insert_of_mem hi)))
          (congrArg (f j) (he j (mem_insert_self _ _)))
      exact fun x => mul_nonneg (hn x) (hf _ _)
    rw [pow_succ' r,← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (weighted_one P f hf hb hb₀ hμ hr (by omega : S.card ≤ k) hg hn) (pow_nonneg hr₀ n))
    simp only [pow_succ' (totalLoad f _),← mul_assoc]
    conv_lhs =>
      arg 2
      ext x
      rw [totalLoad,Finset.mul_sum,Finset.sum_mul]
    rw [Law.sum]
    conv_rhs =>
      lhs
      arg 2
      ext x
      rw [totalLoad,Finset.mul_sum]
    rw [Law.sum,Finset.sum_mul]
    exact sum_le_sum fun j _ => hi j

end LinearCycles.ListChoice
end
