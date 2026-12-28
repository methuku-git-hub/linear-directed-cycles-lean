module

public import LinearCycles.SiteDiscard
public import LinearCycles.DeepWidth

/-! A single threshold for all the site bounds. The slot count per piece and the exponent of the bulk threshold are fixed before taking the common scale large. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sites
open Finset Pieces Real
open scoped Classical

variable {Ω I V : Type} [Fintype Ω] [Fintype V] {N D K M s : ℕ} {a : I} {v : V}
variable {δ ρ σ τ η μ : ℝ} {S : Finset V}

open Filter

def cutoff (N D : ℕ) := ((N:ℝ)^D)⁻¹
def inflation (N : ℕ) := (N:ℝ)^((1:ℝ)/20000)

structure Scale (M D N : ℕ) : Prop where
  large : M^2+2 ≤ N
  degree : 2 ≤ D
  ends : 4*(deepWidth N:ℝ)*M ≤ inflation N
  small : slotRate (deepWidth N) ≤ cutoff N (3*D)

theorem polylog_small {t : ℝ} (ht : 0 < t) (B : ℝ) (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, B*(deepWidth N:ℝ) ≤ (N:ℝ)^t := by
  have hl := (isLittleO_log_rpow_rpow_atTop ((10:ℕ):ℝ) ht).bound
    (by positivity : (0:ℝ) < 1/(2*B))
  have hu := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hu.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually hl] with N hn hN
  change 1 ≤ log (N:ℝ) at hn
  have he : 1 ≤ (log (N:ℝ))^10 := one_le_pow₀ hn
  have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ (log (N:ℝ))^10)
  simp only [rpow_natCast,norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ (log (N:ℝ))^10),
    abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^t),one_div,inv_mul_eq_div] at hN
  have hx := (le_div_iff₀ (by positivity : 0 < 2*B)).mp hN
  unfold deepWidth
  nlinarith only [hx,mul_le_mul_of_nonneg_left (by linarith : (⌈(log (N:ℝ))^10⌉₊:ℝ)
    ≤ 2*(log (N:ℝ))^10) hb.le]

theorem scale_eventually (M : ℕ) (hd : 2 ≤ D) : ∀ᶠ N in atTop, Scale M D N := by
  filter_upwards [eventually_ge_atTop (M^2+2),
    polylog_small (by norm_num : (0:ℝ) < 1/20000) (4*((M:ℝ)+1)) (by positivity),
    deep_saving (by norm_num : (0:ℝ) < 1/20) (by positivity : 0 < 8*exp 3) (3*D)] with N hn hu hh
  have hN : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨hn,hd,le_trans ?_ hu,?_⟩
  · nlinarith only [Nat.cast_nonneg (α := ℝ) (deepWidth N)]
  rw [cutoff,← one_div,le_div_iff₀ (by positivity),slotRate,sub_eq_add_neg,exp_add]
  refine le_trans (le_of_eq ?_) (hh (deepWidth N) le_rfl)
  rw [decay,show 1/20*curved (deepWidth N) = curved (deepWidth N)/20 by ring]
  ring

end LinearCycles.Sites
end
