module

public import LinearCycles.InitialData

/-! Exponential weights in one family, including the separate estimates at ends and at bulk sites. -/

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

theorem one : 1 ≤ (N:ℝ) := hs.size ▸ L.large

theorem large : 1000 ≤ (N:ℝ) := hs.enough.trans (tiltCap_le hs.one)

theorem pos : 0 < (N:ℝ) := zero_lt_one.trans_le hs.one

theorem cpos : 0 < c₀ :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hs.floor) (by positivity)

theorem local_moment (q : Item Ω) (i : I) (v : V) :
    (∑ t ∈ siteRows D i v, tilted S D s N (firstSlope D₂ α) q t) ≤
      tiltCap N * D.site s i v + trialRate N (D₂+1) := by
  rw [← site_sum]
  refine tilt_sum hs.pos (fun t => s.nonneg _ _) ?_ _
  refine le_trans ?_ (hs.byFamily q i)
  simp only [family,ite_mul,zero_mul,← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => mul_nonneg (s.nonneg _ _) (exp_pos _).le)
  exact fun t ht => mem_filter.mpr ⟨mem_univ _,(mem_siteRows.mp ht).1⟩

theorem local_end (q : Item Ω) (hv : v ∈ D.ends i) :
    2 / L.cap i v * (∑ t ∈ siteRows D i v, tilted S D s N (firstSlope D₂ α) q t) ≤
      10 / (tiltCap N)^4 := by
  have h₁ := hs.pos
  have h₂ := L.positive i v
  have h₃ := tiltCap_pos N
  have hh : trialRate N (D₂+1) * (tiltCap N)^4 ≤ L.cap i v := by
    refine (mul_le_mul_of_nonneg_left (tiltCap_four hs.one) (by unfold trialRate; positivity)).trans ?_
    refine le_trans ?_ (hs.pin _ _ hv)
    rw [trialRate,trialRate,pow_succ]
    exact le_of_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_left (hs.local_moment q i v) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ h₂ (by positivity)]
  linarith only [hh,hs.endLoad i v hv]

theorem local_bulk (q : Item Ω) (hv : v ∉ D.ends i) :
    2 / L.cap i v * (∑ t ∈ siteRows D i v, tilted S D s N (firstSlope D₂ α) q t) ≤
      10 / (N:ℝ)^6 := by
  have hp := hs.pos
  have ht := L.positive i v
  have hh : tiltCap N * D.site s i v + trialRate N (D₂+1) ≤ 5 * (N:ℝ) * trialRate N D₂ := by
    have hi := mul_le_mul (tiltCap_le hs.one) (hs.bulkLoad i v hv)
      (D.site_nn s i v) hp.le
    have hm := (rate_anti hs.one (Nat.le_succ D₂)).trans
      (le_mul_of_one_le_left (by unfold trialRate; positivity) hs.one)
    linarith only [hi,hm]
  refine (mul_le_mul_of_nonneg_left ((hs.local_moment q i v).trans hh) (by positivity)).trans ?_
  rw [hs.bulk i v hv,trialRate,trialRate]
  have hd := hs.deep
  have hk := hs.high
  have hw := hs.wide
  have hl := pow_le_pow_right₀ hs.one (show D₂/2+7 ≤ D₂ by omega)
  rw [pow_add] at hl
  field_simp
  linarith only [hl]

end Start
end Limits

end LinearCycles.ListChoice
end
