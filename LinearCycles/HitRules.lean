module

public import LinearCycles.RetainedTerms

/-! Test each retained site, including when a proposal makes another contact at a common end. Ignoring weak hits does not change the corrections. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Lists
variable {D : Lists I V Ω} {q : Item Ω} {x : Proposals Ω} {v : V}
  {T : I → V → ℝ} {i : I} {N : ℕ}

def struck (D : Lists I V Ω) (q : Item Ω) (x : Proposals Ω) (v : V) :=
  v ∈ D.foot q ∧ ∃ i, v ∈ D.offered i (x i) ∧ (v ∉ D.ends q.1 ∨ v ∉ D.ends i)

def exposure (D : Lists I V Ω) (T : I → V → ℝ) (i : I) (x : Proposals Ω) :=
  ∑ l, D.weakPay T i l (x l)

def mixing (D : Lists I V Ω) (T : I → V → ℝ) (N : ℕ) (i : I) (x : Proposals Ω) :=
  clip (D.exposure T i x / allowance N - 1)

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem mix_range (D : Lists I V Ω) (T : I → V → ℝ) (N : ℕ) (i : I) (x : Proposals Ω) :
    0 ≤ D.mixing T N i x ∧ D.mixing T N i x ≤ 1 := clip_mem _

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem no_mix (hn : 0 < (N:ℝ)) (he : D.exposure T i x ≤ allowance N) :
    D.mixing T N i x = 0 := by
  have hp : 0 < allowance N := by unfold allowance; positivity
  have hs := (div_le_iff₀ hp).mpr (by simpa using he : D.exposure T i x ≤ 1 * allowance N)
  rw [mixing,clip,max_eq_left (sub_nonpos.mpr hs),min_eq_right zero_le_one]

omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem all_mix (hn : 0 < (N:ℝ)) (he : 2*allowance N ≤ D.exposure T i x) :
    D.mixing T N i x = 1 := by
  have hp : 0 < allowance N := by unfold allowance; positivity
  have hs := (le_div_iff₀ hp).mpr he
  rw [mixing,clip,min_eq_left ((show 1 ≤ D.exposure T i x / allowance N - 1 by
    linarith only [hs]).trans (le_max_right _ _))]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem strong_or_weak (hv : D.struck q x v) :
    D.strong q.1 v ∨ ∃ i, v ∈ D.offered i (x i) ∧ D.weakHit q.1 i v := by
  obtain ⟨_,i,hi,he⟩ := hv
  by_cases hs : D.strong q.1 v
  · exact .inl hs
  exact .inr ⟨i,hi,he.resolve_left (mt (D.covers q.1 v) hs),hs⟩

end Lists

namespace Retained
variable {D : Lists I V Ω} {q : Item Ω} {x : Proposals Ω}
    {R U : Retained V} {r : Key V → ℝ} {c : ℝ}

def hit (R : Retained V) (D : Lists I V Ω) (q : Item Ω) (x : Proposals Ω) :=
  ∃ v ∈ R.sites, D.struck q x v

def hard (R : Retained V) (D : Lists I V Ω) (q : Item Ω) (x : Proposals Ω) :=
  ∃ v ∈ R.sites, D.struck q x v ∧ D.strong q.1 v

def numerator (R : Retained V) (D : Lists I V Ω) (q : Item Ω)
    (r : Key V → ℝ) (x : Proposals Ω) := Capped.raw R.keys r (R.hit D q x)

def hardValue (R : Retained V) (D : Lists I V Ω) (q : Item Ω)
    (r : Key V → ℝ) (x : Proposals Ω) := Capped.raw R.keys r (R.hard D q x)

def mixed (R : Retained V) (D : Lists I V Ω) (q : Item Ω)
    (r : Key V → ℝ) (x : Proposals Ω) (c : ℝ) :=
  (1-c) * R.numerator D q r x + c * R.hardValue D q r x

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]

theorem hard_hit (hh : R.hard D q x) : R.hit D q x := by
  obtain ⟨v,hv,h₁,_⟩ := hh
  exact ⟨v,hv,h₁⟩

theorem mixed_zero (hh : R.hard D q x) : R.mixed D q r x c = 0 := by
  simp only [mixed,numerator,hardValue,Capped.raw,ite_eq_left hh,ite_eq_left (hard_hit hh),
    mul_zero,zero_add]

theorem hard_dominates (R : Retained V) (D : Lists I V Ω) (q : Item Ω) (r : Key V → ℝ)
    (x : Proposals Ω) : R.numerator D q r x ≤ R.hardValue D q r x := by
  by_cases hh : R.hit D q x
  · rw [numerator,Capped.raw,ite_eq_left hh]
    exact (Capped.raw_bounds _ _ _).1
  simp only [numerator,hardValue,Capped.raw,ite_eq_right hh,ite_eq_right (mt hard_hit hh),le_refl]

theorem mixed_range (R : Retained V) (D : Lists I V Ω) (q : Item Ω) (r : Key V → ℝ)
    (x : Proposals Ω) (hc : 0 ≤ c ∧ c ≤ 1) :
    0 ≤ R.mixed D q r x c ∧ R.mixed D q r x c ≤ 2 := by
  have h := Capped.raw_bounds R.keys r (R.hit D q x)
  have k := Capped.raw_bounds R.keys r (R.hard D q x)
  unfold mixed numerator hardValue
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hc.2) h.1) (mul_nonneg hc.1 k.1)
  linarith only [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hc.2),
    mul_le_mul_of_nonneg_left k.2 hc.1]

end Retained

end LinearCycles.ListChoice
end
