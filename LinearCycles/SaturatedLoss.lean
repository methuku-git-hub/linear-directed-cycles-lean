module

public import LinearCycles.LossReasons

/-! Each saturated offer can account for only one row and one column. The incidence count controls both shortage roles separately. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable [Fintype E] {V : Type} {src dst : E → V} {m₀ : E → Prop}
  {O F : Finset (Cell E)} {S H : Finset E} {v : V} {b : Bool} {K D cap : ℝ}
  {q : Cell E}
variable (w : Wiring src m₀)

def touching (F : Finset (Cell E)) (W : Finset E) :=
  F.filter fun q => q.1 ∈ W ∨ q.2 ∈ W

omit [Fintype E] in
theorem mem_touching : q ∈ touching F W ↔ q ∈ F ∧ (q.1 ∈ W ∨ q.2 ∈ W) := mem_filter

omit [Fintype E] in
theorem touches_of_end (h : q ∈ F) (he : endAt b q ∈ W) : q ∈ touching F W :=
  mem_touching.mpr ⟨h,by cases b; exact .inl he; exact .inr he⟩

omit [Fintype E] in
theorem end_sum (F : Finset (Cell E)) (b : Bool) (U : Finset E) :
    ∑ x ∈ U, (lineAt F b x).card = (F.filter fun q => endAt b q ∈ U).card :=
  sum_card_fiberwise_eq_card_filter F U (endAt b)

omit [Fintype E] in
theorem spent_bound (hk : 0 < K) (hf : ((touching F W).card:ℝ) < K * W.card/2000)
    (b : Bool) : ((W.filter (spent F K b)).card:ℝ) < (W.card:ℝ)/20 := by
  let U := W.filter (spent F K b)
  have hs : F.filter (fun q => endAt b q ∈ U) ⊆ touching F W := fun q h =>
    touches_of_end (mem_filter.mp h).1 (filter_subset _ _ (mem_filter.mp h).2)
  have hh : (∑ x ∈ U, K/100) ≤ ∑ x ∈ U, ((lineAt F b x).card:ℝ) :=
    sum_le_sum fun _ h => (mem_filter.mp h).2
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,end_sum] at hh
  have he := (hh.trans (Nat.cast_le.mpr (card_le_card hs))).trans_lt hf
  apply lt_of_mul_lt_mul_left _ hk.le
  change K*U.card < _
  linarith only [he]

omit [Fintype E] in
theorem union_count {P Q : E → Prop} (W : Finset E) :
    ((W.filter (fun x => P x ∨ Q x)).card:ℝ) ≤
      (W.filter P).card + (W.filter Q).card := by
  have hs : W.filter (fun x => P x ∨ Q x) ⊆ W.filter P ∪ W.filter Q := by
    intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact mem_union.mpr (h'.imp (fun p => mem_filter.mpr ⟨h,p⟩)
      (fun q => mem_filter.mpr ⟨h,q⟩))
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

omit [Fintype E] in
theorem roles_count (W : Finset E) (P : Bool → E → Prop)
    (h : ∀ b, ((W.filter (P b)).card:ℝ) < (W.card:ℝ)/20) :
    ((W.filter (fun x => ∃ b, P b x)).card:ℝ) < (W.card:ℝ)/10 := by
  have hh : W.filter (fun x => ∃ b, P b x) = W.filter (fun x => P false x ∨ P true x) :=
    filter_congr fun _ _ => by simp
  rw [hh]
  refine (union_count W).trans_lt ?_
  linarith [h false,h true]

end LinearCycles.Cascade
end
