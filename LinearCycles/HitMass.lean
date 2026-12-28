module

public import LinearCycles.Reservations

/-! Joint jumps outside the supports of the observables. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Law
open scoped Classical
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
  (P : ∀ i, Law (Ω i))

namespace Tests
variable {P} {ν : Type} [Fintype ν] (F : Tests P ν) (J : ℕ → ι)
  (j : ℕ) (x : ∀ i, Ω i)

/-- Sum of all current terms whose path has a tested hit at a fixed outcome. -/
def hitMass (s : Finset ν) (a : Ω (J j)) :=
  ∑ v ∈ s, if F.H v (J j) a then F.term J v j x else 0

omit [Fintype ν] in
theorem mean_hitMass (s : Finset ν) :
    (P (J j)).mean (F.hitMass J j x s) =
      ∑ v ∈ s, q P (F.H v) (J j) * F.term J v j x := by
  unfold hitMass
  rw [Law.sum]
  apply sum_congr rfl
  intro v _
  unfold q prob
  rw [← scale_right]
  apply Law.congr
  intro a _
  by_cases he : F.H v (J j) a <;> simp [he]

omit [Fintype ν] in
theorem outside_jump (s : Finset ν) (hs : ∀ v ∈ s, J j ∉ F.I v)
    (hsmall : ∀ v ∈ s, q P (F.H v) (J j) ≤ 1/2) (hj : J j ∉ past J j)
    {B : ℝ} (hm : ∀ a, F.hitMass J j x s a ≤ B) (a : Ω (J j)) :
    ∑ v ∈ s, |F.term J v (j+1) (Function.update x (J j) a) - F.term J v j x| ≤ 3 * B := by
  have hm' := ((P (J j)).mono (g := fun _ => B) hm).trans_eq (mean_const _ B)
  rw [F.mean_hitMass] at hm'
  have hb := add_le_add (hm a) (mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 2))
  refine le_trans ?_ (hb.trans_eq (by ring : B+2*B=3*B))
  rw [hitMass,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have he : F.term J v (j+1) (Function.update x (J j) a) =
      F.term J v j x * factor P (F.H v) (J j) a := by
    unfold term
    rw [past_succ]
    exact outside _ _ (F.hit v) _ _ _ _ (F.support v) (F.observable v) _ hj (hs v hv) _
  rw [he,← mul_sub_one,abs_mul,abs_of_nonneg (F.nonneg J v j x)]
  refine (mul_le_mul_of_nonneg_left (factor_abs_bound P (F.H v) _ (hsmall v hv) a)
    (F.nonneg J v j x)).trans_eq ?_
  rw [mul_add,mul_ite,mul_one,mul_zero]
  ring

omit [Fintype ν] in
/-- A hit can be assigned to any one of its additional admissible marks.
Only the number of marks available to this outcome enters the bound. -/
theorem bound_by_marks {κ : Type} (s : Finset ν) (a : Ω (J j)) (r : Finset κ)
    (marked : κ → ν → ℝ) (M A : ℝ) (hM : 0 < M)
    (h0 : ∀ k ∈ r, ∀ v ∈ s, 0 ≤ marked k v)
    (hA : ∀ k ∈ r, ∑ v ∈ s, marked k v ≤ A)
    (h : ∀ v ∈ s, F.H v (J j) a → ∃ k ∈ r, M * F.term J v j x ≤ 2 * marked k v) :
    F.hitMass J j x s a ≤ 2*r.card*A/M := by
  rw [le_div_iff₀ hM,hitMass,Finset.sum_mul]
  have hh : ∑ k ∈ r, ∑ v ∈ s, marked k v ≤ r.card * A := by
    simpa using sum_le_sum hA
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring : 2*(r.card*A)=2*r.card*A))
  rw [sum_comm (s := r),Finset.mul_sum]
  apply sum_le_sum
  intro v hv
  by_cases he : F.H v (J j) a
  · rw [ite_eq_left he,mul_comm]
    obtain ⟨k,hk,hk'⟩ := h v hv he
    exact hk'.trans (mul_le_mul_of_nonneg_left (single_le_sum (fun l hl => h0 l hl v hv) hk)
      (by norm_num))
  rw [ite_eq_right he,zero_mul]
  exact mul_nonneg (by norm_num) (sum_nonneg fun k hk => h0 k hk v hv)

end Tests

end LinearCycles.Law
end
