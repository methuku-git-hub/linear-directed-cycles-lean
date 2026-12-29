module

public import LinearCycles.LocalCondition

/-! A condition on the sum of local nonnegative costs. The number of terms may be arbitrarily large. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

variable {A : Type} [Fintype A]

theorem choose_below (Q : Law A) (f : A → ℝ) :
    ∃ x, Q.mass x ≠ 0 ∧ f x ≤ Q.mean f := by
  obtain ⟨y,hy⟩ := positive_atom Q
  let S := univ.filter fun x => Q.mass x ≠ 0
  obtain ⟨x,hx,hh⟩ := exists_min_image S f ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  refine ⟨x,(mem_filter.mp hx).2,?_⟩
  rw [← Q.mean_const (f x),mean,mean]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : Q.mass z = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (hh z (mem_filter.mpr ⟨mem_univ _,hz⟩)) (Q.nonneg _)

theorem extra_sum {I : Type} (U : Finset I) (f : I → (∀ i, Ω i) → ℝ)
    (hf : ∀ i ∈ U, ∀ x, 0 ≤ f i x) (hs : ∀ i ∈ U, ∃ S : Finset ι, S.card ≤ 5 ∧ Depends S (f i))
    {b : ℝ} (hb : ∑ i ∈ U, (independent P).mean (f i) ≤ b) :
    CanImpose P (fun x => ∑ i ∈ U, f i x ≤ 2*b) := by
  intro Q hQ
  obtain ⟨x,hx,hle⟩ := choose_below Q (fun x => ∑ i ∈ U, f i x)
  refine ⟨x,hx,hle.trans ?_⟩
  rw [Law.sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨S,hc,hd⟩ := hs i hi
  exact hQ S hc _ (hf i hi) hd

end LinearCycles.Law
end
