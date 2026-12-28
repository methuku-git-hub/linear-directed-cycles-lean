module

public import DirectedCycles.Basic

/-! Expectations on finite spaces, allowing atoms of mass zero. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open scoped Classical

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  norm : ∑ x, mass x = 1

namespace Law
variable {Ω : Type} [Fintype Ω] (p : Law Ω)

def mean (f : Ω → ℝ) : ℝ := ∑ x, p.mass x * f x
def prob (A : Ω → Prop) := p.mean (fun x => if A x then 1 else 0)

theorem prob_sum (A : Ω → Prop) :
    p.prob A = ∑ x, if A x then p.mass x else 0 := by simp [prob,mean,mul_ite]

@[simp] theorem mean_const (a : ℝ) : p.mean (fun _ => a) = a := by
  rw [mean,← Finset.sum_mul,p.norm,one_mul]

theorem plus (f g : Ω → ℝ) :
    p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem minus (f g : Ω → ℝ) :
    p.mean (fun x => f x - g x) = p.mean f - p.mean g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

theorem scale (c : ℝ) (f : Ω → ℝ) :
    p.mean (fun x => c*f x) = c * p.mean f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem scale_right (c : ℝ) (f : Ω → ℝ) :
    p.mean (fun x => f x*c) = p.mean f*c := by simp [mean,mul_assoc,Finset.sum_mul]

theorem sum {ι : Type} (s : Finset ι) (f : Ω → ι → ℝ) :
    p.mean (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, p.mean (fun x => f x i) := by
  simp only [mean,Finset.mul_sum]
  exact Finset.sum_comm

theorem mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : p.mean f ≤ p.mean g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i))

theorem congr {f g : Ω → ℝ} (h : ∀ x, p.mass x ≠ 0 → f x = g x) : p.mean f = p.mean g := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : p.mass i = 0
  · simp [he]
  rw [h i he]

theorem ge_zero {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.mean f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (h i)

theorem prob_range (A : Ω → Prop) : 0 ≤ p.prob A ∧ p.prob A ≤ 1 := by
  constructor
  · apply p.ge_zero; intro x; split <;> norm_num
  · exact (p.mono (g := fun _ => 1) (by intro x; split <;> norm_num)).trans_eq (p.mean_const _)

theorem prob_compl (A : Ω → Prop) : p.prob (fun x => ¬ A x) = 1 - p.prob A := by
  rw [eq_sub_iff_add_eq,prob,prob,← plus]
  refine (p.congr (g := fun _ => 1) ?_).trans (p.mean_const 1)
  intro x _
  by_cases h : A x <;> simp [h]

theorem prob_union (A B : Ω → Prop) :
    p.prob (fun x => A x ∨ B x) ≤ p.prob A + p.prob B := by
  unfold prob
  rw [← plus]
  apply p.mono
  intro x
  by_cases h : A x <;> by_cases k : B x <;> simp [h,k]

def point (x : Ω) : Law Ω where
  mass y := if x = y then 1 else 0
  nonneg y := by split <;> norm_num
  norm := by simp

@[simp] theorem mean_point (x : Ω) (f : Ω → ℝ) : (point x).mean f = f x := by
  simp [mean,point,ite_mul]

def conditioned (A : Ω → Prop) (h : 0 < p.prob A) : Law Ω where
  mass x := (if A x then p.mass x else 0) / p.prob A
  nonneg x := div_nonneg (by split; exact p.nonneg x; exact le_rfl) h.le
  norm := by
    rw [← Finset.sum_div,← prob_sum]
    exact div_self h.ne'

theorem mean_conditioned (A : Ω → Prop) (h : 0 < p.prob A) (f : Ω → ℝ) :
    (p.conditioned A h).mean f = p.mean (fun x => if A x then f x else 0) / p.prob A := by
  unfold mean
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  simp only [conditioned,div_mul_eq_mul_div,ite_mul,zero_mul,mul_ite,mul_zero]

end Law
end LinearCycles
end
