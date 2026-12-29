module

public import LinearCycles.InitialLocal

/-! Use the initial unweighted decay and the exponential moment at one root to sum the tilted weights through distant pairs. -/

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

theorem margin : exp (100*S.horizon) * trialRate N J₀ ≤ trialRate N 12 := by
  have hp := hs.pos
  have hh := hs.high
  have hu := hs.deep
  refine (mul_le_mul_of_nonneg_right hs.ceiling (by unfold trialRate; positivity)).trans ?_
  rw [trialRate,trialRate,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add]
  exact pow_le_pow_right₀ hs.one (by omega)

theorem first_decay (hvz : S.horizon < S.metric.dist v z) :
    exp (100*S.horizon) * (∑ t ∈ pairRows D (v,z), s.item t) ≤ 3 * trialRate N 12 := by
  have hp := hs.pos
  have hl : exp (100*S.horizon) * exp (-(200*S.metric.dist v z)) ≤ trialRate N 12 := by
    rw [trialRate,one_div,← exp_add]
    nth_rw 1 [← exp_log hp]
    rw [← exp_nat_mul,← exp_neg,exp_le_exp]
    push_cast
    linarith only [log_nonneg hs.one,hs.horizon,hvz]
  refine (mul_le_mul_of_nonneg_left (hs.pair v z) (exp_pos _).le).trans ?_
  have hc := mul_le_of_le_one_left
    (mul_pos (exp_pos (100*S.horizon)) (exp_pos (-(200*S.metric.dist v z)))).le hs.small
  linarith only [hl,hc,hs.margin]

theorem pair_moment (q : Item Ω) (v z : V) :
    (∑ t ∈ pairRows D (v,z), tilted S D s N (firstSlope D₂ α) q t) ≤
      tiltCap N * (∑ t ∈ pairRows D (v,z), s.item t) + trialRate N (D₂+1) := by
  refine tilt_sum hs.pos (fun t => s.nonneg _ _) ?_ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
    (fun t _ _ => mul_nonneg (s.nonneg _ _) (exp_pos _).le)) (hs.byRoot q v)
  intro t ht
  obtain ⟨ht,h₁,h₂,_⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,h₁,h₂,h₂⟩

theorem distant_moment (q : Item Ω) (hvz : S.horizon < S.metric.dist v z) :
    exp (100*S.horizon) * (∑ t ∈ pairRows D (v,z), tilted S D s N (firstSlope D₂ α) q t) ≤
      4 * trialRate N 10 := by
  have hp := hs.pos
  refine (mul_le_mul_of_nonneg_left (hs.pair_moment q v z) (exp_pos _).le).trans ?_
  have hx := (mul_le_mul_of_nonneg_left (rate_anti hs.one (hs.wide.trans (Nat.le_succ D₂)))
    (exp_pos _).le).trans (hs.margin.trans (rate_anti hs.one (by decide : 10 ≤ 12)))
  have ht : (N:ℝ) * trialRate N 12 ≤ trialRate N 10 := by
    refine le_trans ?_ (rate_anti hs.one (by decide : 10 ≤ 11))
    unfold trialRate
    exact le_of_eq (by field_simp)
  have he := mul_le_mul (tiltCap_le hs.one) (hs.first_decay hvz)
    (mul_nonneg (exp_pos _).le (sum_nonneg (fun _ _ => s.nonneg _ _))) hp.le
  linarith only [hx,ht,he]

theorem root_moment (q : Item Ω) (v : V) :
    trialRate N (2*K) * (∑ t ∈ pairRows D (v,v), tilted S D s N (firstSlope D₂ α) q t) ≤
      4 * trialRate N 10 := by
  have hp := hs.pos
  have hh := hs.high
  have hl : (∑ t ∈ pairRows D (v,v), s.item t) ≤ 3 := by
    have ht := hs.pair v v
    rw [S.metric.self,mul_zero,neg_zero,exp_zero,mul_one] at ht
    have hu : trialRate N J₀ ≤ 1 := one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hs.one)
      |>.trans_eq (by norm_num)
    linarith only [hu,ht,hs.small]
  have hu : trialRate N (D₂+1) ≤ N := by
    refine (rate_anti hs.one (Nat.zero_le _)).trans ?_
    simpa [trialRate] using hs.one
  have hm := mul_le_mul (tiltCap_le hs.one) hl (sum_nonneg fun _ _ => s.nonneg _ _) hp.le
  refine (mul_le_mul_of_nonneg_left ((hs.pair_moment q v v).trans (add_le_add hm hu))
    (by unfold trialRate; positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (rate_anti hs.one (show 11 ≤ 2*K by omega)) (by positivity)).trans ?_
  unfold trialRate
  exact le_of_eq (by field_simp;ring)

end Start
end Limits

end LinearCycles.ListChoice
end
