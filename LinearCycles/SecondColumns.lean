module

public import LinearCycles.FirstColumns
public import LinearCycles.FirstPairs

/-! Sum the global column charges by the root and then the second site. Each list has at most the square of the size parameter many sites. -/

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

theorem distant_columns (q : Item Ω) (v : V) :
    (∑ t, distantRate S D v q t * tilted S D s N (firstSlope D₂ α) q t) ≤
      (N:ℝ)^2 * (4 * trialRate N 10) := by
  have hp := hs.pos
  simp only [distantRate,Finset.sum_mul]
  rw [sum_comm]
  refine le_trans (b := ∑ _ ∈ D.foot q, 4 * trialRate N 10) (sum_le_sum fun z _ => ?_) ?_
  · by_cases hh : S.horizon < S.metric.dist v z
    · simpa only [hh,true_and,ite_mul,zero_mul,← sum_filter,← Finset.mul_sum,pairRows]
        using hs.distant_moment q hh
    simp only [hh,false_and,↓reduceIte,zero_mul,sum_const_zero]
    unfold trialRate
    positivity
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hs.short.length q.1 q.2) (by unfold trialRate; positivity)

theorem strong_columns (q : Item Ω) (v : V) :
    (∑ t, L.strongRate S D v q t * tilted S D s N (firstSlope D₂ α) q t) ≤
      (N:ℝ)^2 * (8 * trialRate N 10) := by
  have hp := hs.pos
  by_cases hv : D.strong q.1 v
  · simp only [strongRate,hv,↓reduceIte,hs.size,hs.power,add_mul,sum_add_distrib]
    have hh : (∑ t, (if rooted D (v,v) t then trialRate N (2*K) else 0) *
        tilted S D s N (firstSlope D₂ α) q t) ≤ 4 * trialRate N 10 := by
      simp only [ite_mul,zero_mul,← sum_filter,← Finset.mul_sum]
      exact hs.root_moment q v
    have ht := le_mul_of_one_le_left (show 0 ≤ 4*trialRate N 10 by unfold trialRate; positivity)
      (one_le_pow₀ hs.one (n := 2))
    linarith only [hh,ht,hs.distant_columns q v]
  simp only [strongRate,hv,↓reduceIte,zero_mul,sum_const_zero]
  unfold trialRate
  positivity

theorem global_columns (hΓ : ∀ j, Γ j ≤ 2) (q : Item Ω) :
    (∑ t, Γ t.1 * s.item t * (L.globalRate S D q t *
      exp (firstSlope D₂ α * S.interaction D N q t))) ≤ 2/100000 := by
  have hp := hs.pos
  refine le_trans (b := 2 * ∑ t, L.globalRate S D q t *
    tilted S D s N (firstSlope D₂ α) q t) ?_ ?_
  · rw [Finset.mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [show Γ t.1 * s.item t * (L.globalRate S D q t *
        exp (firstSlope D₂ α * S.interaction D N q t)) =
      Γ t.1 * (L.globalRate S D q t * tilted S D s N (firstSlope D₂ α) q t) by
        unfold tilted; ring]
    exact mul_le_mul_of_nonneg_right (hΓ _) (mul_nonneg (L.global_nn _ _ _ _) (tilted_nn _ _ _ _ _ _ _))
  simp only [globalRate,Finset.sum_mul]
  rw [sum_comm]
  have hh := sum_le_sum (s := D.foot q) (fun v _ => hs.strong_columns q v)
  rw [sum_const,nsmul_eq_mul] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_right (hs.short.length q.1 q.2)
    (by unfold trialRate; positivity))
  have ht := tiny_cost (m := 4) (b := 10) hs.large (by decide)
  rw [show 10 / (N:ℝ)^10 = 10 * (1/(N:ℝ)^10) by ring] at ht
  unfold trialRate at hu
  linarith only [hu,ht,show 0 ≤ (N:ℝ)^4 * (1 / (N:ℝ)^10) by positivity]

end Start
end Limits

end LinearCycles.ListChoice
end
