module

public import LinearCycles.PostedPrice

/-! Use the new premiums and decreased exponent to compare the columns, interaction terms and removal payments of the actual and preliminary cuts. -/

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
variable {cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)}
variable {H : Finset (I × I)} {C : Finset I} {f : ∀ i, Ω i} {s' : State I V Ω}
  {B' : Board V} {M c₀ : ℝ} {Z : V × V → ℕ → ℝ}

def posted (F : RoundData I V Ω) (x : Proposals Ω) (B' : Board V) (s' : State I V Ω)
    (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)) (i : I) :=
  F.L.charges F.S F.D (F.nextPremium x) (F.ρ-F.dropRate)
    (F.L.prices F.S F.D B' (F.nextY cuts x) s'.item) s'.item i

namespace Ready
variable (hr : F.Ready) (hc : F.Compared x B' s')
include hr

theorem next_lower (x : Proposals Ω) (i : I) : 1 ≤ F.nextPremium x i :=
  (hr.round.pins.premium_range _ _ (by unfold priceScale; positivity) _ i).1

theorem fixed_next (hb : B'.Admissible) :
    Fixed B' (F.nextPremium x) (F.nextY cuts x) (F.ρ-F.dropRate) :=
  ⟨hb,hr.next_lower _,fun _ => (exp_pos _).le,sub_nonneg.mpr hr.slope⟩

theorem posted_valid (x : Proposals Ω) (B' : Board V) (s' : State I V Ω)
    (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)) (i : I) : (F.posted x B' s' cuts i).Valid :=
  Limits.valid (hr.next_lower x) (prices_nn (fun _ => (exp_pos _).le) _ _ _ _ _)
    (W := s'.item) (fun _ => s'.nonneg _ _) _ _ _ _ _

include hc

omit hr [Fintype V] in
theorem posted_row (i : I) (q : Item Ω) :
    family s'.item i q ≤ family F.s.item i q * F.row true q x := by
  by_cases he : q.1 = i
  · simp only [family,he,↓reduceIte]
    exact hc.le q
  simp [family,he]

theorem posted_col (i : I) (c : Item Ω ⊕ Item Ω) :
    weight (F.nextPremium x) s'.item i c ≤ weight F.Γ F.s.item i c * F.col true c x := by
  cases c with
  | inl q =>
    simp only [Limits.weight,col,boost,Sum.elim_inl,mul_one]
    exact posted_row hc i q
  | inr q =>
    simp only [Limits.weight,col,boost,Sum.elim_inr]
    refine (mul_le_mul_of_nonneg_left (hc.le q) (zero_le_one.trans (hr.next_lower x q.1))).trans_eq ?_
    have hp := zero_lt_one.trans_le (hr.base q.1)
    unfold RoundData.preliminary
    field_simp

theorem posted_link (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)) (i : I)
    (q : Item Ω) (c : Item Ω ⊕ Item Ω) :
    (F.posted x B' s' cuts i).net.link q c ≤ (F.moved i true x).link q c := by
  have hd := hr.posted_valid x B' s' cuts i
  have hh := mul_le_mul (posted_row hc i q) (hr.posted_col hc i c) (hd.col c)
    (mul_nonneg (hr.family_nn i q) (hr.row_bounds true q x).1)
  refine (mul_le_mul_of_nonneg_right hh (hd.rate q c)).trans_eq ?_
  simp only [posted,old,charges,moved,Charges.moved,Charges.net,discount,N]
  rw [sub_mul,sub_eq_add_neg,exp_add]
  ring

theorem posted_column (cuts : I → Cut (Item Ω) (Item Ω ⊕ Item Ω)) (i : I)
    (c : Item Ω ⊕ Item Ω) :
    (F.posted x B' s' cuts i).net.column c ≤ (F.moved i true x).column c := by
  refine (mul_le_mul_of_nonneg_left (hr.posted_col hc i c) ((hr.valid i).fee c)).trans_eq ?_
  exact (mul_assoc _ _ _).symm

end Ready
end RoundData

end LinearCycles.ListChoice
end
