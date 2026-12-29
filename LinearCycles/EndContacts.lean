module

public import LinearCycles.TrialBudget

/-! Pay for every discarded list through one of its contacts with an earlier end. This estimate uses the current site caps. -/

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
variable {p : ℝ}
variable [Fintype V] {T : I → V → ℝ} {l : I} {a : Option (Ω l)} {δ : ℝ}
variable {η : ℝ} {F : ∀ i, Option (Ω i) → Prop}
    {x : ∀ i, Option (Ω i)} {C : Finset I}
variable {τ : I → ℝ} {f : ∀ i, Ω i} (ht : D.Pins T N)

def contactCost (T : I → V → ℝ) (U : Finset V) (i : I) := ∑ v ∈ U, T i v

include ht in
omit [DecidableEq I] in
theorem Capped.omitted (hc : D.Capped s T) (i : I) :
    D.skipped s i ≤ contactCost T s.past i := by
  let Z := s.past.filter (· ∈ D.ends i)
  refine le_trans (b := ∑ v ∈ Z, D.site s i v) ?_ ?_
  · simp only [skipped,site,sum_filter]
    rw [sum_comm (s := Z)]
    refine sum_le_sum fun a _ => ?_
    have hn (v : V) (_ : v ∈ Z) :
        0 ≤ (if v ∈ D.sites i a then s.weight i a else 0) := by
      split <;> [exact s.nonneg _ _; exact le_rfl]
    split
    next h =>
      unfold clear at h
      push Not at h
      obtain ⟨v,hv,he,hp⟩ := h
      exact (ite_eq_left hv).symm.trans_le (single_le_sum hn (mem_filter.mpr ⟨hp,he⟩))
    exact sum_nonneg hn
  exact (sum_le_sum fun _ hv => hc.bound ht (mem_filter.mp hv).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => ht.nn _ v)

include ht in
omit [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem cost_union (U W : Finset V) (i : I) :
    contactCost T (U ∪ W) i ≤ contactCost T U i + contactCost T W i := by
  unfold contactCost
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ => ht.nn _ _)

omit [Fintype I] [Fintype V] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem cost_split (D : Lists I V Ω) (T : I → V → ℝ) (δ : ℝ) (hne : l ≠ i) (a : Option (Ω l)) :
    (∑ v ∈ (D.offered l a).filter (· ∈ D.ends l), T i v) =
      D.endPay T δ i l a + D.tinyPay T δ i l a := by
  rw [sum_filter,endPay,tinyPay,bill,bill,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : δ ≤ T i v
  · simp [high,low,hne,hv,not_lt.mpr hv]
  simp [high,low,hne,hv,lt_of_not_ge hv]

omit [Fintype V] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem Survivors.contact_sum (hc : D.Survivors T δ η F x C)
    (hf : ∀ l ∈ Lists.active x, x l = some (f l)) (hi : i ∉ C) :
    contactCost T (D.acceptedEnds C f) i =
      (∑ l ∈ C, D.endPay T δ i l (x l)) + ∑ l ∈ C, D.tinyPay T δ i l (x l) := by
  have hd : (C : Set I).PairwiseDisjoint fun l =>
      (D.sites l (f l)).filter (· ∈ D.ends l) := by
    intro j hj l hl hn
    have hh := hc.apart hj hl hn
    rw [hf j (hc.active hj),hf l (hc.active hl)] at hh
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) hh
  rw [contactCost,acceptedEnds,sum_biUnion hd,← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hn : l ≠ i := fun e => hi (e ▸ hl)
  rw [← cost_split D T δ hn,hf l (hc.active hl),offered]

end Lists

end LinearCycles.ListChoice
end
