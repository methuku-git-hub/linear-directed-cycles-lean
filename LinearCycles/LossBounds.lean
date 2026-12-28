module

public import LinearCycles.InformationLoss

/-! The information loss vanishes when every endpoint is sufficiently rare.
At the other extreme, few rare endpoints and a small tag mean force a stop. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Restriction
open DirectedCycles Finset Real
open scoped Classical

variable {a b p : ℝ}

open Info
variable {Ω V : Type} [Fintype Ω] [Fintype V] {P : Law Ω} {F : Ω → V} {τ : Ω → ℝ} {f : ℝ}

theorem loss_small (ht : ∀ x, 0 ≤ τ x)
    (hm : ∀ v, (push P F).mass v ≤ exp (-(f+1))) :
    loss P F τ f = 0 := by
  have h (x) : retain P F τ f x = 1 := by
    apply screen_one (by linarith)
    exact (mul_le_of_le_one_left ((push P F).nonneg _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (ht x)))).trans (hm _)
  rw [loss,show retain P F τ f = fun _ => 1 from funext h,P.mean_const,sub_self]

theorem loss_degree {d : ℝ} (hd : 0 < d) (ht : ∀ x, 0 ≤ τ x)
    (hm : ∀ v, (push P F).mass v ≤ 4/d)
    (hl : 0 < loss P F τ f) : log d < log 4 + f + 1 := by
  by_contra! hn
  apply hl.ne'
  apply loss_small ht
  intro v
  apply (hm v).trans
  rw [← log_le_log_iff (by positivity : 0 < 4/d) (exp_pos _),
    log_div (by norm_num) hd.ne',log_exp]
  linarith

theorem rare_endpoints (P : Law Ω) (F : Ω → V) (a : ℝ) :
    P.prob (fun x => (push P F).mass (F x) < exp (-a)) ≤ Fintype.card V * exp (-a) := by
  let G (v : V) := if (push P F).mass v < exp (-a) then (1:ℝ) else 0
  change P.mean (fun x => G (F x)) ≤ _
  rw [← transfer,Law.mean]
  calc
    _ ≤ ∑ _ : V, exp (-a) := by
      refine sum_le_sum fun v _ => ?_
      unfold G
      split
      · rw [mul_one]; exact le_of_lt (by assumption)
      rw [mul_zero]; exact (exp_pos _).le
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]

theorem loss_large (ht : ∀ x, 0 ≤ τ x) (hb : 0 < b) (hf : a+b ≤ f) :
    1 - (Fintype.card V * exp (-a) + P.mean τ / b) ≤ loss P F τ f := by
  let bad (x) := (push P F).mass (F x) < exp (-a)
  have hu : P.mean (retain P F τ f) ≤ P.prob bad + P.mean τ / b := by
    rw [Law.prob,div_eq_mul_inv,← P.scale_right,← P.plus]
    refine P.mono fun x => ?_
    have hh := (retain_mem (P := P) (F := F) (τ := τ) (f := f) x).2
    have hn : 0 ≤ τ x * b⁻¹ := mul_nonneg (ht _) (by positivity)
    split_ifs with hx
    · linarith
    rw [zero_add,← div_eq_mul_inv]
    rcases le_total b (τ x) with he|he
    · exact hh.trans ((one_le_div hb).mpr he)
    have hm := le_of_not_gt hx
    have hg : exp (-f) ≤ exp (-τ x) * (push P F).mass (F x) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
      rw [← exp_add,exp_le_exp]; linarith
    rw [retain,screen_zero (by linarith) hg]
    exact div_nonneg (ht _) hb.le
  exact sub_le_sub_left (hu.trans (add_le_add_left (rare_endpoints P F a) _)) _

theorem forced (ht : ∀ x, 0 ≤ τ x) (hb : 0 < b) (hf : a+b ≤ f)
    (hv : Fintype.card V * exp (-a) ≤ 1/10) (hm : P.mean τ ≤ b/10) :
    4 / 5 ≤ loss P F τ f := by
  refine le_trans ?_ (loss_large ht hb hf)
  linarith [(div_le_iff₀ hb).mpr (by linarith : P.mean τ ≤ 1/10*b)]

end LinearCycles.Restriction
end
