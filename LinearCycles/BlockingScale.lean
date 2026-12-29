module

public import LinearCycles.BlockingSelect
public import LinearCycles.ReserveScale

/-! The numerical thresholds for the final choice. The exponent loss in the moment estimate is absorbed with 10,000 candidates per family. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

open Filter Sampling

def blockerCap (N : ℕ) := (N:ℝ)^(-(7:ℝ)/1000)
def incomingCap (N : ℕ) := (N:ℝ)^(-(8:ℝ)/10000)
def outgoingCap (N : ℕ) := (N:ℝ)^2
def momentCap (N : ℕ) := (N:ℝ)^(-(6:ℝ)/10000)

structure FinalBudget (k N : ℕ) : Prop where
  limit : k*incomingCap N + k*(k*blockerCap N) ≤ momentCap N
  small : (k+1:ℝ)*(momentCap N ^ k + k*((k*outgoingCap N)*momentCap N ^ (k-1))) ≤ 1/48

theorem final_budget (k : ℕ) (hk : 10000 ≤ k) :
    ∀ᶠ N in atTop, FinalBudget k N := by
  have h₁ : (-(6:ℝ)/10000) * k < 0 := by
    have : (10000:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h₂ : (2:ℝ) + (-6/10000)*((k-1:ℕ):ℝ) < 0 := by
    have : (9999:ℝ) ≤ ((k-1:ℕ):ℝ) := by exact_mod_cast (show 9999 ≤ k-1 by omega)
    linarith
  filter_upwards [eventually_ge_atTop 1,
    scale_compare (2*k) (by norm_num : -(8:ℝ)/10000 < -6/10000),
    scale_compare (2*k*k) (by norm_num : -(7:ℝ)/1000 < -6/10000),
    scale_compare (96*((k:ℝ)+1)) h₁,
    scale_compare (96*((k:ℝ)+1)*k*k) h₂] with N hN ha hb hc hd
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [rpow_mul_natCast hp.le,rpow_zero] at hc
  rw [rpow_add hp,rpow_two,rpow_mul_natCast hp.le,rpow_zero] at hd
  constructor
  · unfold incomingCap blockerCap momentCap
    linarith only [ha,hb]
  unfold momentCap outgoingCap
  linarith only [hc,hd]

theorem Estimates.finish {P : ∀ i, Law (Ω i)} {B : ∀ i j, Ω j → Ω i → Prop} {N : ℕ}
    (h : Estimates P B (blockerCap N) (incomingCap N) (outgoingCap N))
    (hB : ∀ i q a, ¬ B i i q a) (hs : FinalBudget (n+1) N) :
    ∃ f : ∀ i, Ω i, (∀ i, (P i).mass (f i) ≠ 0) ∧ ∀ i j, ¬ B i j (f j) (f i) :=
  (h.budget (by unfold momentCap; positivity : 0 ≤ momentCap N) hs.limit hs.small).select hB

end LinearCycles.ListChoice
end
