module

public import LinearCycles.HitRules

/-! The same interpolation preserves the exponential comparison of both numerators. Both use the normalizer including weak hits. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Retained
variable {D : Lists I V Ω} {q : Item Ω} {x : Proposals Ω}
    {R U : Retained V} {r : Key V → ℝ} {c : ℝ}
    {P : Law (Proposals Ω)} {F : Proposals Ω → Key V → ℝ}

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem hit_mono (hs : U.sites ⊆ R.sites) (hh : U.hit D q x) : R.hit D q x := by
  obtain ⟨v,hv,he⟩ := hh
  exact ⟨v,hs hv,he⟩

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem hard_mono (hs : U.sites ⊆ R.sites) (hh : U.hard D q x) : R.hard D q x := by
  obtain ⟨v,hv,he⟩ := hh
  exact ⟨v,hs hv,he⟩

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem mixed_ratio (hs : U.sites ⊆ R.sites) (hr : U.keys ⊆ R.keys)
    (hc : 0 ≤ c ∧ c ≤ 1) (D : Lists I V Ω) (q : Item Ω) (r : Key V → ℝ)
    (x : Proposals Ω) :
    R.mixed D q r x c ≤ U.mixed D q r x c * exp (∑ j ∈ R.keys \ U.keys, r j) := by
  unfold mixed
  rw [add_mul,mul_assoc,mul_assoc c]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Capped.raw_ratio hr (hit_mono hs) r) (sub_nonneg.mpr hc.2))
    (mul_le_mul_of_nonneg_left (Capped.raw_ratio hr (hard_mono hs) r) hc.1)

def normalizer (R : Retained V) (D : Lists I V Ω) (q : Item Ω) (P : Law (Proposals Ω))
    (F : Proposals Ω → Key V → ℝ) := P.mean fun x => R.numerator D q (F x) x

def relative (R : Retained V) (D : Lists I V Ω) (q : Item Ω) (P : Law (Proposals Ω))
    (F : Proposals Ω → Key V → ℝ) (x : Proposals Ω) (c : ℝ) :=
  R.mixed D q (F x) x c / R.normalizer D q P F

theorem relative_range (hm : 2/3 ≤ R.normalizer D q P F) (hc : 0 ≤ c ∧ c ≤ 1)
    (x : Proposals Ω) :
    0 ≤ R.relative D q P F x c ∧ R.relative D q P F x c ≤ 3 := by
  have hh := R.mixed_range D q (F x) x hc
  have hn : 0 < R.normalizer D q P F := by linarith only [hm]
  exact ⟨div_nonneg hh.1 hn.le,(div_le_iff₀ hn).mpr (by linarith only [hh.2,hm])⟩

theorem relative_ratio (hs : U.sites ⊆ R.sites) (hr : U.keys ⊆ R.keys)
    (hc : 0 ≤ c ∧ c ≤ 1)
    (hm : 0 < R.normalizer D q P F) (hn : 0 < U.normalizer D q P F)
    {d a b : ℝ} (he : U.normalizer D q P F ≤ R.normalizer D q P F * exp d)
    (hb : (∑ j ∈ R.keys \ U.keys, F x j) + b + d = a) :
    R.relative D q P F x c * exp b ≤ exp a * U.relative D q P F x c := by
  have hu := mixed_ratio hs hr hc D q (F x) x
  have ht := U.mixed_range D q (F x) x hc
  have hh := mul_le_mul hu he hn.le (mul_nonneg ht.1 (exp_pos _).le)
  unfold relative
  rw [div_mul_eq_mul_div,mul_div_assoc',div_le_div_iff₀ hm hn]
  rw [← hb,exp_add,exp_add]
  linarith only [mul_le_mul_of_nonneg_right hh (exp_pos b).le]

theorem normalizer_ratio {d : ℝ} (hm : 2/3 ≤ R.normalizer D q P F) (hd : 0 ≤ d)
    (he : U.normalizer D q P F - R.normalizer D q P F ≤ (2/3)*d) :
    U.normalizer D q P F ≤ R.normalizer D q P F * exp d := by
  have hp : 0 < R.normalizer D q P F := by linarith
  linarith only [he,mul_le_mul_of_nonneg_right hm hd,
    mul_le_mul_of_nonneg_left (add_one_le_exp d) hp.le]

end Retained

end LinearCycles.ListChoice
end
