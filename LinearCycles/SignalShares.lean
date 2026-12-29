module

public import LinearCycles.ShiftEffects

/-! A signal receives only a small share of the retained mass of a fixed cut. Sum first over weak sites of the signal, using the bulk cap on the other family. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace RoundData
open Lists Scheme Limits
variable [Fintype V] {F : RoundData I V Ω} {q t : Item Ω}
    {c : Item Ω ⊕ Item Ω} {R U : Retained V} {i j l : I} {a : V × V}
    {x y : Proposals Ω} {v z : V} {w u : ℝ} {b : Bool}
    {κ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {H : Finset V} {o : Option (Ω j)} {W : Item Ω → ℝ}
variable {B₁ : ℕ}
variable {cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)}


structure Prices (F : RoundData I V Ω) : Prop where
  fee : F.L.fee = trialRate F.N (F.d/4)
  weak : ∀ i v, ¬ F.D.strong i v → trialRate F.N F.d ≤ F.T i v
  bulk : ∀ i v, v ∉ F.D.ends i → F.L.cap i v ≤ trialRate F.N (2*F.d)

def portion (F : RoundData I V Ω) (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)) (i l : I) :=
  ∑ q ∈ (cuts i).rows, family F.s.item i q * F.tag q l

namespace Ready
variable (hr : F.Ready)
include hr

theorem portion_nn (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)) (i l : I) :
    0 ≤ F.portion cuts i l :=
  sum_nonneg fun q _ => mul_nonneg (hr.family_nn i q) (F.tag_nn q l)

theorem tag_le (hq : 0 < F.s.item q) (l : I) : F.tag q l ≤ 1 :=
  (single_le_sum (f := F.tag q) (fun l _ => F.tag_nn q l) (mem_univ l)).trans (hr.signal_le hq)

theorem portion_sum (hk : F.GoodCuts cuts) (i : I) : ∑ l, F.portion cuts i l ≤ 2 := by
  unfold portion
  rw [sum_comm]
  refine le_trans (b := ∑ q ∈ (cuts i).rows, family F.s.item i q)
    (sum_le_sum fun q hq => ?_) ?_
  · rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (hr.family_nn i q) (hr.signal_le (price_low _ (hk i) hq).1)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun q _ _ => hr.family_nn i q)) ?_
  rw [total_family]
  exact hr.whole i

theorem end_count_le : endCount F.N ≤ (F.N:ℝ) := by
  have hn : 0 ≤ endCount F.N := by unfold endCount; positivity
  linarith only [hn,hr.round.charge.load]

theorem weak_count (hp : F.Prices) (l : I) :
    ((univ.filter fun v => ¬ F.D.strong l v).card:ℝ) ≤ (F.N:ℝ)^(F.d+1) := by
  have hn := hr.round.charge.pos
  have he := sum_le_sum (s := univ.filter fun v => ¬ F.D.strong l v)
    fun v hv => hp.weak l v (mem_filter.mp hv).2
  have hu := he.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun v _ _ => hr.round.pins.nn l v)).trans ((hr.round.pins.row l).trans hr.end_count_le))
  rw [sum_const,nsmul_eq_mul,trialRate,mul_one_div,div_le_iff₀ (by positivity)] at hu
  rwa [pow_succ']

theorem portion_peak (ht : F.Thin) (hp : F.Prices) (hk : F.GoodCuts cuts) (i l : I) :
    F.portion cuts i l ≤ trialRate F.N (F.d/2) := by
  let H := univ.filter fun v => ¬ F.D.strong l v
  let g (q : Item Ω) (v : V) := if v ∈ F.D.foot q ∧ v ∉ F.D.ends i then
      family F.s.item i q else 0
  have hn (q v) : 0 ≤ g q v := by
    unfold g
    split <;> [exact hr.family_nn _ _;exact le_rfl]
  refine le_trans (b := ∑ q ∈ (cuts i).rows, ∑ v ∈ H, g q v) (sum_le_sum fun q hq => ?_) ?_
  · obtain ⟨hw,hi⟩ := price_low i (hk i) hq
    by_cases hu : forbids F.D q l
    · obtain ⟨v,hv,hz,hs⟩ := hu
      rw [hi] at hz
      exact (mul_le_of_le_one_right (hr.family_nn i q) (hr.tag_le hw l)).trans
        (le_trans (by simp [g,hv,hz]) (single_le_sum (fun z _ => hn q z)
          (show v ∈ H from mem_filter.mpr ⟨mem_univ _,hs⟩)))
    rw [tag,ite_eq_right hu,mul_zero]
    exact sum_nonneg fun v _ => hn q v
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ H, trialRate F.N (2*F.d)) (sum_le_sum fun v _ => ?_) ?_
  · by_cases hv : v ∈ F.D.ends i
    · simp [g,hv]
      unfold trialRate; positivity
    simp only [g,← sum_filter]
    refine le_trans (row_bound hr.round.weight (fun q hq => (mem_filter.mp hq).2.1)
      hr.enforced.sites i) (hp.bulk i v hv)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (hr.weak_count hp l) (by unfold trialRate; positivity)).trans ?_
  have hh := ht.high
  have hd := ht.deep
  simpa only [one_mul] using rate_step (m := F.d+1) (d := 2*F.d) (k := F.d/2)
    hr.round.charge.four (by norm_num : (1:ℝ) ≤ 4^0) (by omega)

end Ready
end RoundData

end LinearCycles.ListChoice
end
