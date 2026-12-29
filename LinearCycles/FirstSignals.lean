module

public import LinearCycles.FirstColumns

/-! Price of all signals before the first round, using the end column bound at every site. -/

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

def signalSlope (N d : ℕ) := 1000*((d:ℝ)+1)*log N

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem signals_zero (hn : 0 < (N:ℝ)) (d : ℕ) (i : I) :
    Signals (signalSlope N d) (fun _ => 0) i = trialRate N (10*(d+1)) := by
  rw [trialRate,one_div,← exp_log (pow_pos hn (10*(d+1))),← exp_neg,log_pow]
  unfold Signals signalSlope
  push_cast
  ring_nf

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem weak_rate (hn : 1 ≤ (N:ℝ)) (ht : trialRate N d ≤ w) (i : I) :
    Signals (signalSlope N d) (fun _ => 0) i ≤ trialRate N 10 * w := by
  have hp := zero_lt_one.trans_le hn
  rw [signals_zero hp]
  refine (rate_anti hn (show 10+d ≤ 10*(d+1) by omega)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by unfold trialRate; positivity))
  rw [trialRate,trialRate,trialRate,pow_add]
  exact le_of_eq (by field_simp)

theorem Start.first_signals [Fintype V] (hs : L.Start S D s N K J₀ D₂ c₀ α)
    (ht : D.Pins T N) (hc : pinCap N ≤ 1)
    (hw : ∀ i v, ¬ D.strong i v → trialRate N d ≤ T i v) (q : Item Ω) :
    signalPrice D (Signals (signalSlope N d) (fun _ => 0)) q ≤ 1/100000 := by
  have hp := hs.pos
  have hn (j : I) (v : V) : 0 ≤ trialRate N 10 * T j v :=
    mul_nonneg (by unfold trialRate; positivity) (ht.nn _ _)
  refine le_trans (b := ∑ j, ∑ v ∈ D.foot q, trialRate N 10 * T j v) (sum_le_sum fun j _ => ?_) ?_
  · split
    next h =>
      obtain ⟨v,hv,_,hh⟩ := h
      exact (weak_rate hs.one (hw j v hh) j).trans (single_le_sum (fun v _ => hn j v) hv)
    exact sum_nonneg (fun v _ => hn j v)
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ D.foot q, 10 / (N:ℝ)^10) (sum_le_sum fun v _ => ?_) ?_
  · rw [← Finset.mul_sum,trialRate]
    refine (mul_le_of_le_one_right (by positivity) ((ht.column _).trans hc)).trans ?_
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hs.short.length q.1 q.2) (by positivity)).trans
    (tiny_cost hs.large (by decide))

end Limits

end LinearCycles.ListChoice
end
