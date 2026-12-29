module

public import LinearCycles.SecondColumns
public import LinearCycles.FirstScores
public import LinearCycles.FirstSignals

/-! Evaluate the cut retaining every row and column. The cost is small uniformly in the number of families. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Limits
open Scheme Lists
variable {D : Lists I V Ω} {S : Scheme V} {L : Limits I V} {q t : Item Ω}
    {W W' P P' : Item Ω → ℝ} {Γ Γ' Y Y' : I → ℝ} {i j : I} {v z : V}
    {B : Board V} {x : Proposals Ω} {s : State I V Ω}
    {ρ₀ ρ₁ : ℝ} {c : Item Ω ⊕ Item Ω}
    {k₀ : Cut (Item Ω) (Item Ω ⊕ Item Ω)}
    {E : Finset (Item Ω)} {h : ℝ}
variable {a : V × V} {t₀ : V} {M₀ : ℝ} {Y₀ : Item Ω → Prop}
variable {T : I → V → ℝ} {N K B₁ d D₂ : ℕ} {p y c₀ M₁ : ℝ} {τ : I → ℝ}
  {Z : V × V → ℕ → ℝ} {H : Finset (I × I)} {f : ∀ i, Ω i}
  {s' : State I V Ω} {J : Finset I}
variable {J₀ : ℕ} {u w α β : ℝ} {A : ℝ}
open Filter

namespace Start
variable (hs : L.Start S D s N K J₀ D₂ c₀ α)
include hs

theorem first_columns (hΓ : ∀ j, Γ j ≤ 2) (q : Item Ω) (i : I) :
    (∑ c, weight Γ s.item i c * (L.coefficient S D i q c *
      exp (firstSlope D₂ α * S.interaction D L.size q (origin c)))) ≤ 4/100000 := by
  rw [Fintype.sum_sum_type,hs.size]
  refine (add_le_add (hs.local_columns q i) (hs.global_columns hΓ q)).trans ?_
  norm_num

theorem all_kept (hΓ : ∀ j, Γ j ≤ 2) (hp : ∀ q, P q ≤ 2/100000) (i : I) :
    (L.charges S D Γ (firstSlope D₂ α) P s.item i).net.cost ⟨univ,univ⟩ ≤ 1/1000 := by
  simp only [Capacity.cost,Capacity.rowCost,Capacity.colCost,mem_univ,↓reduceIte,
    sum_const_zero,add_zero,Charges.kept]
  refine le_trans (b := ∑ q, family s.item i q * (1/1000)) (sum_le_sum fun q _ => ?_) ?_
  · refine mul_le_mul_of_nonneg_left ?_ (family_nn (W := s.item) (fun _ => s.nonneg _ _) _ _)
    refine (add_le_add (hp q) (hs.first_columns hΓ q i)).trans ?_
    norm_num
  rw [← Finset.sum_mul,family_sum]
  change rawAmount s i * _ ≤ _
  rw [hs.unit,one_mul]

theorem first_cost [Fintype V] (hΓ : ∀ j, Γ j ≤ 2)
    (ht : D.Pins T N) (hc : pinCap N ≤ 1)
    (hw : ∀ i v, ¬ D.strong i v → trialRate N d ≤ T i v) (i : I) :
    L.total S D (FirstBoard c₀) Γ (Signals (signalSlope N d) (fun _ => 0))
      (firstSlope D₂ α) s.item i ≤ 1/1000 := by
  rw [total,Capacity.total,mass,hs.unit,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add]
  refine (Capacity.min_le _ ⟨univ,univ⟩).trans (hs.all_kept hΓ ?_ i)
  intro q
  rw [prices,hs.size]
  linarith only [hs.first_price q,hs.first_signals ht hc hw q]

end Start
end Limits

end LinearCycles.ListChoice
end
