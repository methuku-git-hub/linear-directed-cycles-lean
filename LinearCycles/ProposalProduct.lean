module

public import LinearCycles.VectorVisits

/-! In a product of nonnegative sums on independent coordinates, only a shared coordinate needs a joint estimate. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

variable (P : ∀ i, Law (Ω i)) {f g : ∀ i, Ω i → ℝ}

theorem cross_term (hf : ∀ i a, 0 ≤ f i a) (hg : ∀ i a, 0 ≤ g i a) (i j : I) :
    (independent P).mean (fun x => f i (x i) * g j (x j)) ≤
      (if j = i then (P i).mean (fun a => f i a * g i a) else 0) +
        (P i).mean (f i) * (P j).mean (g j) := by
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl,coordinate_mean P i (fun a => f i a*g i a)]
    exact le_add_of_nonneg_right (mul_nonneg ((P i).ge_zero (hf i)) ((P i).ge_zero (hg i)))
  rw [ite_eq_right h,zero_add,Rejection.pair_mean P i j (Ne.symm h) (fun a b => f i a * g j b)]
  simp only [Law.scale,Law.scale_right,le_refl]

theorem cross_sum (hf : ∀ i a, 0 ≤ f i a) (hg : ∀ i a, 0 ≤ g i a) :
    (independent P).mean (fun x => (∑ i, f i (x i)) * (∑ j, g j (x j))) ≤
      (∑ i, (P i).mean (fun a => f i a * g i a)) +
        (∑ i, (P i).mean (f i)) * ∑ j, (P j).mean (g j) := by
  have he := sum_le_sum (s := univ)
    (fun i _ => sum_le_sum (s := univ) (fun j _ => cross_term P hf hg i j))
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,← Finset.mul_sum,← Finset.sum_mul] at he
  simp only [Finset.sum_mul,Finset.mul_sum,Law.sum] at *
  rw [sum_comm]
  exact he

theorem cross_plus_mean {A : Type} [Fintype A] (p : Law A) (f g : A → ℝ) :
    p.mean (fun x => (f x + p.mean f) * (g x + p.mean g)) =
      p.mean (fun x => f x * g x) + 3 * p.mean f * p.mean g := by
  simp only [add_mul,mul_add,Law.plus,Law.scale_right,Law.scale,Law.mean_const]
  ring

theorem cross_one_mean {A : Type} [Fintype A] (p : Law A) (f g : A → ℝ) :
    p.mean (fun x => (f x + p.mean f) * g x) =
      p.mean (fun x => f x * g x) + p.mean f * p.mean g := by
  rw [show (fun x => (f x + p.mean f) * g x) = (fun x => f x * g x + p.mean f * g x)
    from funext fun x => add_mul _ _ _,Law.plus,Law.scale]

end LinearCycles.ListChoice
end
