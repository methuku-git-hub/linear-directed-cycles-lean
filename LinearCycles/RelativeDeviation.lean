module

public import LinearCycles.MixRate

/-! Control both versions of the multiplier by the same nonnegative list tally, and bound the change of mean from interpolation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Retained
open Lists
variable {D : Lists I V Ω} {x : Proposals Ω} {P : Law (Proposals Ω)}
    {q : Item Ω} {v : V} {R U : Retained V} {r : Key V → ℝ}
    {F : Proposals Ω → Key V → ℝ} {T : I → V → ℝ} {N : ℕ} {t : Proposals Ω → ℝ}
    {c e : ℝ} {g : V → ℝ}

def factor (R : Retained V) (D : Lists I V Ω) (P : Law (Proposals Ω))
    (F : Proposals Ω → Key V → ℝ) (T : I → V → ℝ) (N : ℕ) (q : Item Ω) (x : Proposals Ω) :=
  R.relative D q P F x (D.mixing T N q.1 x)

variable (hm : 2/3 ≤ R.normalizer D q P F)
include hm

theorem factor_range (T : I → V → ℝ) (N : ℕ) (x : Proposals Ω) :
    0 ≤ R.factor D P F T N q x ∧ R.factor D P F T N q x ≤ 3 :=
  relative_range hm (D.mix_range _ _ _ _) _

theorem relative_error (hc : 0 ≤ c ∧ c ≤ 1) (x : Proposals Ω) :
    0 ≤ R.relative D q P F x c - R.baseRate D q P F x ∧
    R.relative D q P F x c - R.baseRate D q P F x ≤ 3*c := by
  have hh := rates hm x
  rw [interpolation,add_sub_cancel_left,mul_comm (3:ℝ)]
  exact ⟨mul_nonneg hc.1 (sub_nonneg.mpr hh.2.1),mul_le_mul_of_nonneg_left
    (by linarith only [hh.1,hh.2.2]) hc.1⟩

theorem factor_mean (hh : P.mean (D.mixing T N q.1) ≤ e) :
    1 ≤ P.mean (R.factor D P F T N q) ∧ P.mean (R.factor D P F T N q) ≤ 1 + 3*e := by
  have he (x) : 0 ≤ R.factor D P F T N q x - R.baseRate D q P F x ∧
      R.factor D P F T N q x - R.baseRate D q P F x ≤ 3 * D.mixing T N q.1 x :=
    relative_error hm (D.mix_range T N q.1 x) x
  have hu := P.mono fun x => (he x).2
  have hl := P.ge_zero fun x => (he x).1
  rw [Law.minus,Law.scale,base_mean (by linarith only [hm] : 0 < R.normalizer D q P F)] at hu
  rw [Law.minus,base_mean (by linarith only [hm] : 0 < R.normalizer D q P F)] at hl
  exact ⟨sub_nonneg.mp hl,by linarith only [hu,hh]⟩

theorem Dominated.relative_deviation (ht : R.Dominated D q F t) (hc : 0 ≤ c ∧ c ≤ 1)
    (x : Proposals Ω) :
    |R.relative D q P F x c - 1| ≤ 3*(t x + P.mean t) := by
  have ha : |R.numerator D q (F x) x - 1| ≤ 2*t x :=
    Capped.raw_near (ht x).1 (ht x).2
  have hb : |R.hardValue D q (F x) x - 1| ≤ 2*t x :=
    Capped.raw_near (ht x).1 fun h => (ht x).2 (hard_hit h)
  have hu := (abs_le.mp ha).1
  have hv := (abs_le.mp hb).2
  have hh := R.hard_dominates D q (F x) x
  have h₁ : R.numerator D q (F x) x ≤ R.mixed D q (F x) x c := by
    unfold mixed
    linarith only [mul_le_mul_of_nonneg_left hh hc.1]
  have h₂ : R.mixed D q (F x) x c ≤ R.hardValue D q (F x) x := by
    unfold mixed
    linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hc.2)]
  have hd : 0 < R.normalizer D q P F := by linarith only [hm]
  have he := abs_le.mp (ht.mean P)
  have hn : 0 ≤ 3*(t x + P.mean t) := by linarith only [hu,hv,hh,he.1,he.2]
  have hk := mul_le_mul_of_nonneg_left hm hn
  rw [relative,div_sub_one hd.ne',abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact abs_le.mpr ⟨by linarith only [hu,h₁,he.2,hk],by linarith only [hv,h₂,he.1,hk]⟩

theorem Dominated.tally_error [Fintype V] (ht : R.Dominated D q F (D.tally P g))
    (hg : ∀ v, 0 ≤ g v) (hc : 0 ≤ c ∧ c ≤ 1) (x : Proposals Ω) :
    |R.relative D q P F x c - 1| ≤ 9 * D.tally P g x :=
  (ht.relative_deviation hm hc x).trans (by linarith only [mean_pointwise hg D P x])

end Retained

end LinearCycles.ListChoice
end
