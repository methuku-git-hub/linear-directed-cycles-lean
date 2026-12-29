module

public import LinearCycles.Waiting

/-! Normalize the mass of lists without previous end contacts. The law can be used for new proposals or for the last choice. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {i j : I} {v : V} {N : ℕ}
variable {s t : State I V Ω}

def site (D : Lists I V Ω) (s : State I V Ω) (i : I) (v : V) :=
  ∑ a with v ∈ D.sites i a, s.weight i a

def throughStrong (D : Lists I V Ω) (s : State I V Ω) (v : V) :=
  ∑ i ∈ s.waiting, if D.strong i v then D.site s i v else 0

def Ample (D : Lists I V Ω) (s : State I V Ω) :=
  ∀ i ∈ s.waiting, 1/2 ≤ D.amount s i

def remaining (D : Lists I V Ω) (s : State I V Ω) :
    Lists (↥s.waiting) V (fun i => Ω i.val) where
  sites i := D.sites i.val
  ends i := D.ends i.val
  strong i := D.strong i.val
  covers i := D.covers i.val

omit [Fintype I] [DecidableEq I] in
theorem site_nn (D : Lists I V Ω) (s : State I V Ω) (i : I) (v : V) : 0 ≤ D.site s i v :=
  sum_nonneg fun a _ => s.nonneg i a

namespace Ample
variable (h : D.Ample s)

include h in
omit [Fintype I] [DecidableEq I] in
theorem positive (i : ↥s.waiting) : 0 < D.amount s i.val :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h i.val i.property)

def law (h : D.Ample s) (i : ↥s.waiting) : Law (Ω i.val) where
  mass a := D.eligible s i.val a / D.amount s i.val
  nonneg a := div_nonneg (eligible_le _ _ _ _).1 (h.positive i).le
  norm := by rw [← Finset.sum_div]; exact div_self (h.positive i).ne'

omit [Fintype I] [DecidableEq I] in
theorem mass (i : ↥s.waiting) (a : Ω i.val) : (h.law i).mass a ≤ 2 * s.weight i.val a := by
  apply (div_le_iff₀ (h.positive i)).mpr
  refine (eligible_le _ _ _ _).2.trans ?_
  have hp := mul_le_mul_of_nonneg_left (h i i.property) (s.nonneg i.val a)
  linarith only [hp]

omit [Fintype I] [DecidableEq I] in
theorem hit_bound (i : ↥s.waiting) (v : V) :
    (D.remaining s).hit h.law i v ≤ 2 * D.site s i.val v := by
  rw [hit_mean,Law.mean,site,Finset.mul_sum,sum_filter]
  refine sum_le_sum fun a _ => ?_
  change (h.law i).mass a * (if v ∈ D.sites i.val a then 1 else 0) ≤ _
  split
  · rw [mul_one]
    exact h.mass i a
  rw [mul_zero]

end Ample
end Lists

end LinearCycles.ListChoice
end
