module

public import LinearCycles.FirstPairs
public import LinearCycles.FirstColumns

/-! Zero history has unit comparison factors. The initial pair estimate controls every valid test, including the singleton tests. -/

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

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] in
theorem first_factor (S : Scheme V) (D : Lists I V Ω) (c₀ : ℝ) (a : V × V) (q : Item Ω) :
    S.factor D (FirstBoard c₀) a q = 1 := by
  simp [Scheme.factor,Scheme.logFactor,FirstBoard,Scheme.omitted,contribution,Feedback.energy,clip]

namespace Start
variable (hs : L.Start S D s N K J₀ D₂ c₀ α)
include hs

theorem first_board : (FirstBoard (V := V) c₀).Admissible := ⟨hs.cpos,le_rfl,by
  change (0:ℝ) ≤ 1/32
  norm_num⟩

theorem pair_floor (ha : S.valid a) : 2 * trialRate N J₀ ≤ c₀ * S.scale a := by
  have hp := hs.pos
  have h₁ : exp (4*S.gap a) ≤ exp (100*S.horizon) :=
    exp_le_exp.mpr (by linarith only [gap_le ha,S.horizon_nn])
  have hh := (mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ trialRate N J₀ by unfold trialRate; positivity)).trans
    (hs.margin.trans (rate_anti hs.one (by decide : 2 ≤ 12)))
  have hc : 2 * trialRate N 2 ≤ c₀ := by
    rw [trialRate,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    exact hs.floor
  rw [Scheme.scale,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  linarith only [hh,hc]

theorem first_load (ha : S.valid a) :
    S.load D (FirstBoard c₀) s.item a ≤ 2 := by
  rw [Scheme.load,div_le_iff₀ (normal_pos hs.first_board S a),Scheme.mass,pair_in ha]
  simp only [Scheme.compare,first_factor,mul_one]
  have hh : exp (-(200*S.metric.dist a.1 a.2)) ≤ S.scale a :=
    exp_le_exp.mpr (by unfold gap;linarith only [S.metric.nn a.1 a.2])
  refine le_trans (hs.pair a.1 a.2) ?_
  change _ ≤ 2*(c₀*S.scale a)
  linarith only [hs.pair_floor ha,mul_le_mul_of_nonneg_left hh hs.cpos.le]

theorem first_score (ha : S.valid a) :
    S.score D (FirstBoard c₀) s.item a ≤ 0 := by
  have hn := Scheme.load_nn hs.first_board (W := s.item) (fun t => s.nonneg _ _) S D a
  have hl := Real.log_le_log (show 0 < 1 + S.load D (FirstBoard c₀) s.item a by linarith only [hn])
    (show 1 + S.load D (FirstBoard c₀) s.item a ≤ 3 by linarith only [hs.first_load ha])
  rw [Scheme.score,show (∑ h ∈ S.steps a, (FirstBoard c₀).signal a h) = 0 from sum_eq_zero fun _ _ => rfl,
    sub_zero]
  exact sub_nonpos.mpr hl

theorem first_price (q : Item Ω) : S.price D (FirstBoard c₀) s.item N q ≤ 1/100000 := by
  have he : S.excess D (FirstBoard c₀) s.item q = 0 := by
    refine sum_eq_zero fun a ha => ?_
    rw [max_eq_right (hs.first_score (mem_tests.mp ha).1)]
    norm_num
  rw [Scheme.price,he,min_eq_right zero_le_one,add_zero]
  simp only [first_factor,sum_const,nsmul_eq_mul,mul_one]
  refine (div_le_div_of_nonneg_right (Scheme.count hs.short S q) (by positivity)).trans ?_
  refine le_trans ?_ (tiny_cost (b := 30) (m := 4) hs.large (by decide))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by norm_num)) (by positivity)

end Start
end Limits

end LinearCycles.ListChoice
end
