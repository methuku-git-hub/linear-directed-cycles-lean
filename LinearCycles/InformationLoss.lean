module

public import LinearCycles.Screen
public import LinearCycles.ObservedInfo

/-! The retained and terminal laws from a provisional walk. The information
cost includes all internal boundary tags, even when an endpoint is fixed. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Restriction
open DirectedCycles Finset Real
open scoped Classical

variable {a b p : ℝ}

open Info
variable {Ω V : Type} [Fintype Ω] [Fintype V] {P : Law Ω} {F : Ω → V} {τ : Ω → ℝ} {f : ℝ}

def retain (P : Law Ω) (F : Ω → V) (τ : Ω → ℝ) (f : ℝ) (x : Ω) :=
  screen f (f+1) (exp (-τ x) * (push P F).mass (F x))

def loss (P : Law Ω) (F : Ω → V) (τ : Ω → ℝ) (f : ℝ) :=
  1 - P.mean (retain P F τ f)

theorem loss_eq : loss P F τ f = P.mean (fun x => 1 - retain P F τ f x) := by
  rw [Law.minus,P.mean_const,loss]

theorem retain_mem (x : Ω) : 0 ≤ retain P F τ f x ∧ retain P F τ f x ≤ 1 :=
  screen_mem _ _ _

theorem loss_range : 0 ≤ loss P F τ f ∧ loss P F τ f ≤ 1 := by
  refine ⟨?_,sub_le_self _ (P.ge_zero fun x => (retain_mem _).1)⟩
  rw [loss_eq]
  exact P.ge_zero fun x => sub_nonneg.mpr (retain_mem x).2

def accepted (h : loss P F τ f < 1) : Law Ω where
  mass x := P.mass x * retain P F τ f x / (1-loss P F τ f)
  nonneg x := div_nonneg (mul_nonneg (P.nonneg _) (retain_mem _).1) (sub_nonneg.mpr h.le)
  norm := by
    rw [← sum_div]
    exact (div_eq_iff (sub_pos.mpr h).ne').mpr (by rw [one_mul,loss,sub_sub_cancel]; rfl)

def failed (h : 0 < loss P F τ f) : Law Ω where
  mass x := P.mass x * (1 - retain P F τ f x) / loss P F τ f
  nonneg x := div_nonneg (mul_nonneg (P.nonneg _) (sub_nonneg.mpr (retain_mem _).2)) h.le
  norm := by rw [← sum_div]; exact (div_eq_iff h.ne').mpr (by rw [one_mul,loss_eq]; rfl)

theorem failed_score (h : 0 < loss P F τ f) {x : Ω} (hx : (failed h).mass x ≠ 0) :
    -log ((push P F).mass (F x)) + τ x < f+1 := by
  have hh := left_ne_zero_of_mul (div_ne_zero_iff.mp hx).1
  have he := right_ne_zero_of_mul (div_ne_zero_iff.mp hx).1
  have hr : retain P F τ f x ≠ 1 := fun e => he (by rw [e,sub_self])
  have ha : exp (-(f+1)) < exp (-τ x) * (push P F).mass (F x) := screen_loss (by linarith) hr
  have hb := log_lt_log (exp_pos _) ha
  rw [log_mul (exp_pos _).ne' (has_mass P F x hh),log_exp,log_exp] at hb
  linarith

theorem accepted_tax (h : loss P F τ f < 1) (hp : loss P F τ f ≤ 1/2) (v : V) :
    (accepted h).mean (fun x => if F x = v then exp (-τ x) else 0) ≤ 2*exp (-f) := by
  let m := (push P F).mass v
  have hu (x : Ω) : (accepted h).mass x ≤ 2 * P.mass x := by
    rw [accepted,div_le_iff₀ (sub_pos.mpr h)]
    nlinarith [(retain_mem (P := P) (F := F) (τ := τ) (f := f) x).2,P.nonneg x]
  have hx (x : Ω) (hv : F x = v) (he : (accepted h).mass x ≠ 0) :
      exp (-τ x) * m ≤ exp (-f) := by
    have hn := right_ne_zero_of_mul (div_ne_zero_iff.mp he).1
    unfold m
    rw [← hv]
    exact (screen_positive (by linarith) hn).le
  by_cases hm : m = 0
  · have hz (x : Ω) (he : (accepted h).mass x ≠ 0) : F x ≠ v := by
      intro hv
      exact has_mass P F x (left_ne_zero_of_mul (div_ne_zero_iff.mp he).1) (by rw [hv]; exact hm)
    rw [(accepted h).congr (g := fun _ => 0) (fun x he => ite_eq_right (hz x he)),
      Law.mean_const]
    positivity
  have hm' : 0 < m := ((push P F).nonneg v).lt_of_ne (Ne.symm hm)
  apply le_of_mul_le_mul_right _ hm'
  calc
    _ ≤ ∑ x, (2*exp (-f)) * (if F x = v then P.mass x else 0) := by
      rw [Law.mean,Finset.sum_mul]
      refine sum_le_sum fun x _ => ?_
      split_ifs with hv
      · by_cases he : (accepted h).mass x = 0
        · rw [he,zero_mul,zero_mul]; exact mul_nonneg (by positivity) (P.nonneg _)
        rw [mul_assoc]
        exact (mul_le_mul (hu x) (hx x hv he) (by positivity) (by linarith [P.nonneg x])).trans_eq
          (by ring)
      simp
    _ = _ := by rw [← Finset.mul_sum]; rfl

end LinearCycles.Restriction
end
