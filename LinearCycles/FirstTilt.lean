module

public import LinearCycles.PrincipalState

/-! Control the initial exponential tilt by splitting at a fixed small power of the size. The reduced exponent is positive and independent of the size. -/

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

def tiltCap (N : ℕ) := exp (log N / 100000)

def firstSlope (D₂ : ℕ) (α : ℝ) := α / (1 + 100000*((D₂:ℝ)+112))

theorem firstSlope_pos (ha : 0 < α) (D₂ : ℕ) : 0 < firstSlope D₂ α := by
  unfold firstSlope
  positivity

theorem tiltCap_pos (N : ℕ) : 0 < tiltCap N := exp_pos _

theorem tiltCap_le (hn : 1 ≤ (N:ℝ)) : tiltCap N ≤ N := by
  conv_rhs => rw [← exp_log (zero_lt_one.trans_le hn)]
  exact exp_le_exp.mpr (by linarith only [log_nonneg hn])

theorem tiltCap_large : ∀ᶠ N : ℕ in atTop, 1000 ≤ tiltCap N := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (100000 * log 1000))] with N hn
  change 100000 * log 1000 ≤ log (N:ℝ) at hn
  exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 1000)).mp (by linarith only [hn])

theorem split_exp (hn : 0 < (N:ℝ)) (D₂ : ℕ) (α u : ℝ) :
    exp (firstSlope D₂ α * u) ≤ tiltCap N + exp (α*u) / (N:ℝ)^(D₂+112) := by
  rcases le_or_gt (exp (firstSlope D₂ α * u)) (tiltCap N) with he | he
  · exact he.trans (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (tiltCap_pos _).le)
  rw [le_div_iff₀ (by positivity),← exp_log hn,← exp_nat_mul,← exp_add,exp_le_exp]
  have hh : log (N:ℝ) ≤ 100000 * (firstSlope D₂ α * u) := by
    have hu := exp_lt_exp.mp he
    linarith only [hu]
  have hi := mul_le_mul_of_nonneg_left hh (show 0 ≤ ((D₂:ℝ)+112) by positivity)
  have hs : (1 + 100000*((D₂:ℝ)+112)) * firstSlope D₂ α = α := by
    unfold firstSlope
    field_simp
  push_cast
  linarith only [hi,congrArg (fun t => t*u) hs]

theorem tilt_sum {X : Type} {F : Finset X} {W J : X → ℝ} (hn : 0 < (N:ℝ))
    (hw : ∀ x, 0 ≤ W x) (hm : ∑ x ∈ F, W x * exp (α * J x) ≤ (N:ℝ)^111) (D₂ : ℕ) :
    ∑ x ∈ F, W x * exp (firstSlope D₂ α * J x) ≤
      tiltCap N * (∑ x ∈ F, W x) + trialRate N (D₂+1) := by
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (split_exp hn D₂ α (J x)) (hw x)).trans ?_
  simp only [mul_add,← mul_div_assoc,sum_add_distrib,← Finset.sum_div,← Finset.sum_mul]
  rw [mul_comm (tiltCap N)]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right hm (by positivity)).trans_eq ?_)
  rw [show D₂ + 112 = (D₂+1)+111 by omega,pow_add,trialRate]
  field_simp

end Limits

end LinearCycles.ListChoice
end
