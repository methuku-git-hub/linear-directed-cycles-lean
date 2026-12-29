module

public import LinearCycles.SignalControl
public import LinearCycles.CostPowers

/-! The two change bounds suffice at the required precision and tail exponent. The controls here isolate the remaining dependency check. -/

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


namespace Ready
variable (hr : F.Ready) {A : Proposals Ω → ℝ} {U : Finset I}
include hr

theorem control (ht : F.Margin B₁) (hl : DependsOn F.trial.law U A)
    {f : (j : I) → Option (Ω j) → ℝ} (hf : FromRest A f)
    (hu : ∀ j o, f j o ≤ trialRate F.N (F.d/6))
    (he : ∑ j, (F.trial.law j).mean (f j) ≤ (F.N:ℝ)^(5*F.K+20)*F.p) :
    CostControl F.trial.law F.N F.p U A := by
  have ha := ht.room
  have hh := ht.high
  refine ⟨hl,f,_,_,hf,hu,hr.endScale.rate_pos _,he,mul_nonneg (by positivity) F.trial.pos.le,?_⟩
  rw [mul_comm _ F.p,ht.small]
  exact Lists.cost_powers hr.round.charge.four (by omega)

theorem hard_control (ht : F.Margin B₁) (hp : F.Prices)
    (hi : i ∈ F.s.waiting) (hk : (F.old i).net.Proper κ)
    (hl : DependsOn F.trial.law U (F.value i κ false)) :
    CostControl F.trial.law F.N F.p U (F.value i κ false) :=
  hr.control ht hl (hr.hard_cost_jump hi hk)
    (fun j o => (hr.value_peak ht hp.fee hk j o).trans (rate_anti F.L.large (by omega)))
    ((hr.value_mean ht.toThin hi hk).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ F.L.large (by omega)) F.trial.pos.le))

theorem signal_control (ht : F.Margin B₁) (hp : F.Prices)
    (hi : i ∈ F.s.waiting) (hk : F.GoodCuts cuts) (hs : SignalScale F.N F.d)
    (hl : DependsOn F.trial.law U (F.signalCost cuts i)) :
    CostControl F.trial.law F.N F.p U (F.signalCost cuts i) :=
  hr.control ht hl (hr.signal_cost_jump hk hs i) (hr.signal_effect_peak hk ht hp i)
    (hr.signal_effect_mean hk ht.toThin hi)

end Ready
end RoundData

end LinearCycles.ListChoice
end
