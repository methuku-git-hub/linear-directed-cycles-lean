module

public import LinearCycles.EnforcedState
public import LinearCycles.TailScale
public import LinearCycles.ScorePhase

/-! Recover the principal bounds from finite cut costs and verify the margin for paying the global erasures. -/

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

theorem Enforced.principal (hc : S.Controlled N p c₀ M₁) (hk : goal N/2 ≤ phase N p k)
    (hl : L.size = N)
    (he : L.Enforced S D (S.board N p c₀ M₁ k Z) Γ Y s.item)
    (hn : L.Within S D (S.board N p c₀ M₁ k Z) Γ Y ρ₀ s)
    (hf : Fixed (S.board N p c₀ M₁ k Z) Γ Y ρ₀)
    (ht : ∀ i v, v ∈ D.ends i → L.cap i v ≤ T i v)
    (hb : ∀ i v, v ∉ D.ends i → L.cap i v ≤ smallLoad N) :
    D.Principal T S.metric N p (c₀*S.multiplier) S.fog k s := by
  have ha := he.affordable hf.signal
  rw [hl] at ha
  exact hc.principal hk ha he.distant.bound (fun _ hi => (hn.range hf hi).1)
    (fun _ hi => (hn.range hf hi).2) (fun i _ v hv => (he.sites.site i v).trans (ht i v hv))
    (fun i _ v hv => (he.sites.site i v).trans (hb i v hv))

theorem horizon_power (hs : S.LossScale N K B₁ d) :
    exp (100*S.horizon) ≤ (N:ℝ)^(25*K) := by
  have hn : 1 ≤ (N:ℝ) := by linarith only [hs.charge.four]
  have hu : exp (4*S.horizon) ≤ (N:ℝ)^K :=
    (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ hn)).trans hs.multiplier
  rw [show 100*S.horizon = ↑(25:ℕ)*(4*S.horizon) by norm_num;ring,exp_nat_mul,
    Nat.mul_comm 25,pow_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hu _

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (Ω i)] in
theorem adequate (hs : S.LossScale N K B₁ d) (hd : 100*K ≤ d)
    (hfee : L.fee = trialRate N (d/4))
    (hl : ∀ i v, D.strong i v → L.cap i v ≤ trialRate N (d/2+K)) :
    L.Adequate S D := by
  have hn : 1 ≤ (N:ℝ) := by linarith only [hs.charge.four]
  intro i v hv
  rw [hfee,remoteFloor,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  have hp := hs.charge.pos
  refine (mul_le_mul (hl i v hv) (horizon_power hs) (exp_pos _).le (hs.rate _).le).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (rate_anti hn (show d/4+25*K ≤ d/2+K by omega)) (by positivity)).trans ?_
  rw [trialRate,trialRate,pow_add]
  exact le_of_eq (by field_simp)

end Limits

end LinearCycles.ListChoice
end
