module

public import LinearCycles.CappedInsertion

/-! Allow a hit to set the numerator to zero. These bounds also hold for intermediate numerators in the insertion order. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Capped
variable {A : Type} {R U : Finset A} {f g : A → ℝ} {x y t : ℝ}
variable {J K : Prop} {d : ℝ}

def raw (R : Finset A) (f : A → ℝ) (J : Prop) := if J then 0 else value R f

theorem raw_bounds (R : Finset A) (f : A → ℝ) (J : Prop) :
    0 ≤ raw R f J ∧ raw R f J ≤ 2 := by
  rw [raw]
  split
  · norm_num
  exact ⟨(bounds R f).1.le,(bounds R f).2⟩

theorem raw_change (R : Finset A) (f g : A → ℝ) (J : Prop) :
    |raw R f J - raw R g J| ≤ 2 * ∑ i ∈ R, |f i - g i| := by
  unfold raw
  split
  · rw [sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  exact change R f g

variable [DecidableEq A]

theorem raw_ratio (hr : U ⊆ R) (hj : K → J) (f : A → ℝ) :
    raw R f J ≤ raw U f K * exp (∑ i ∈ R \ U, f i) := by
  by_cases he : J
  · rw [raw,ite_eq_left he]
    exact mul_nonneg (raw_bounds U f K).1 (exp_pos _).le
  simpa only [raw,ite_eq_right he,ite_eq_right (mt hj he)] using add_ratio hr f

theorem raw_insert (hr : U ⊆ R) (hj : K → J) (hd : 0 ≤ d) (he : J → ¬K → 1 ≤ d)
    (f : A → ℝ) :
    |raw R f J - raw U f K| ≤ 2 * (d + ∑ i ∈ R \ U, |f i|) := by
  have hn : 0 ≤ ∑ i ∈ R \ U, |f i| := sum_nonneg fun _ _ => abs_nonneg _
  by_cases hk : K
  · rw [raw,raw,ite_eq_left hk,ite_eq_left (hj hk),sub_self,abs_zero]
    positivity
  rw [raw,raw,ite_eq_right hk]
  split
  next h =>
    rw [zero_sub,abs_neg,abs_of_pos (bounds U f).1]
    linarith only [(bounds U f).2,hn,he h hk]
  linarith only [add_bound hr f,hd]

omit [DecidableEq A] in
theorem raw_near (ht : (∑ i ∈ R, |f i|) ≤ t) (hj : J → 1 ≤ t) :
    |raw R f J - 1| ≤ 2*t := by
  rw [raw]
  split
  next h => rw [zero_sub,abs_neg,abs_one]; linarith only [hj h]
  linarith only [near_one R f,ht]

theorem raw_error (hr : U ⊆ R) (hj : K → J) (hd : 0 ≤ d) (he : J → ¬K → 1 ≤ d)
    (ht : (∑ i ∈ R, |f i|) ≤ t) (hh : J → 1 ≤ t) :
    raw U f K - raw R f J ≤ 2*d - (∑ i ∈ R \ U, f i) + 5*t * ∑ i ∈ R \ U, |f i| := by
  by_cases h : J
  · have hb : raw U f K ≤ 2*d := by
      by_cases hk : K
      · rw [raw,ite_eq_left hk]
        positivity
      linarith only [he h hk,(raw_bounds U f K).2]
    have hn : 0 ≤ ∑ i ∈ R \ U, |f i| := sum_nonneg fun _ _ => abs_nonneg _
    have hs : (∑ i ∈ R \ U, f i) ≤ ∑ i ∈ R \ U, |f i| := sum_le_sum fun _ _ => le_abs_self _
    linarith only [hb,(raw_bounds R f J).1,hs,hn,mul_le_mul_of_nonneg_right (hh h) hn]
  rw [raw,raw,ite_eq_right h,ite_eq_right (mt hj h)]
  linarith only [linear_error hr ht,hd]

end Capped

end LinearCycles.ListChoice
end
