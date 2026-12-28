module

public import LinearCycles.EarlyCost

/-! The raw last piece bounds the maximum atom of every provisional law.
At length one the estimate follows directly, before any splitting argument. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Real
variable {X : Digraph V} {e : V} {ρ ε : ℝ}

def RawCap (D : Model A V) (ρ : ℝ) :=
  ∀ v, D.law.prob (fun a => D.last [a] = v) ≤ ρ

omit [Fintype V] in
theorem strict_one {x : List A} (hx : x.length = 1) : strict D.test x = 1 := by
  have he : (inside 0 1).erase (0,1) = ∅ := by
    ext i; simp only [mem_erase,mem_inside,notMem_empty,iff_false,Ne,Prod.ext_iff]; omega
  rw [strict,internal,hx,he,prod_empty]

variable {D} (hs : ∀ x, x.length = 1 → D.early x = 1)
include hs
omit [Fintype V] in
theorem first_one : D.provisional 1 = 1 := by
  unfold provisional preSum
  rw [← avg_const D.law 1 1]
  refine avg_congr _ fun x hx => ?_
  rw [pre,D.strict_one hx,hs x hx,mul_one]

variable (hm : D.RawCap ρ)
include hm

omit [Fintype V] in
theorem first_cap (v : V) : D.observed D.test 1 v ≤ ρ := by
  unfold observed
  rw [show D.preSum D.test 1 = 1 from first_one hs,div_one,singleton_avg]
  refine le_trans (le_of_eq ?_) (hm v)
  unfold Law.prob
  apply Law.congr
  intro a _
  rw [pre,D.strict_one (by simp),hs _ (by simp),mul_one]

omit [Fintype V] in
theorem test_one (ht : ∀ x, 0 ≤ D.tax x) (hu : ρ ≤ exp (-(D.score 1 + 1))) :
    ∀ x, x.length = 1 → D.test x = 1 := by
  intro x hx
  rw [test_eq,hx,hs _ hx,one_mul]
  apply screen_one (by linarith)
  refine (mul_le_mul_of_nonneg_left ((first_cap hs hm _).trans hu) (exp_pos _).le).trans ?_
  exact mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr (ht x)))

omit hs
omit [Fintype V] in
theorem last_cap (hf : D.Framed X e) (v : V) (k : ℕ) (hk : 0 < k) :
    avg D.law (k+1) (atEnd D.last (D.pre D.test) v) ≤ D.sigma k * ρ := by
  rw [avg_append,← show avg D.law k (fun x => weight D.test x * ρ) = D.sigma k * ρ from
    avg_scale_right _ _ _ _]
  refine avg_mono _ fun x hx => ?_
  obtain ⟨g,_,hg⟩ := hf.move x
  rw [singleton_avg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm (g⁻¹ • v)) (weight_mem D.test_unit x).1)
  rw [Law.prob,← Law.scale]
  apply Law.mono
  intro a
  rw [atEnd,hg,eq_inv_smul_iff]
  split
  · rw [mul_one]
    have h := strict_upper D.test_unit (by omega : 0 < x.length)
      (by simp : x.length < (x++[a]).length)
    simp only [part,List.take_length,List.drop_left,List.take_left,List.drop_zero] at h
    exact (mul_le_of_le_one_right (strict_mem D.test_unit _).1 (D.unit _).2).trans
      (h.trans (mul_le_of_le_one_right (weight_mem D.test_unit _).1 (weight_mem D.test_unit _).2))
  simp

end LinearCycles.Intervals.Model
end
