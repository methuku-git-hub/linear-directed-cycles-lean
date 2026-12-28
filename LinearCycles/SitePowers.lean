module

public import LinearCycles.SiteScale

/-! Numerical estimates for the rare-slot deletion with threshold N to the power minus three times the bulk exponent. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sites
open Finset Pieces Real
open scoped Classical

variable {Ω I V : Type} [Fintype Ω] [Fintype V] {N D K M s : ℕ} {a : I} {v : V}
variable {δ ρ σ τ η μ : ℝ} {S : Finset V}

variable (h : Scale M D N)
include h

theorem Scale.two : 2 ≤ (N:ℝ) := by
  have := h.large
  exact_mod_cast (by omega : 2 ≤ N)

theorem Scale.pos : 0 < (N:ℝ) := by linarith [h.two]

theorem Scale.width : (M:ℝ)^2 ≤ N := by
  have := h.large
  exact_mod_cast (by omega : M^2 ≤ N)

theorem Scale.slots {m : ℕ} (hm : m ≤ N*M) : (m:ℝ) ≤ (N:ℝ)^2 := by
  have hu : M ≤ N := (show M ≤ M^2 by nlinarith).trans (by have := h.large; omega)
  rw [sq]
  exact_mod_cast hm.trans (Nat.mul_le_mul_left _ hu)

theorem Scale.thin {m : ℕ} (hm : m ≤ N*M) :
    (m:ℝ) * cutoff N (3*D) ≤ cutoff N D / 2 := by
  have hp := h.pos
  have hd := h.degree
  have ha := pow_le_pow_right₀ (by linarith [h.two] : 1 ≤ (N:ℝ)) (by omega : 3+D ≤ 3*D)
  have hb : (2:ℝ)*m ≤ (N:ℝ)^3 := by
    rw [show 3=2+1 from rfl,pow_succ,mul_comm ((N:ℝ)^2)]
    exact mul_le_mul h.two (h.slots hm) (by positivity) hp.le
  simp only [cutoff]
  field_simp
  rw [pow_add] at ha
  nlinarith only [ha,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (N:ℝ)^D)]

theorem Scale.pairs {m k : ℕ} (hm : m ≤ N*M) (hk : (k:ℝ)*cutoff N D ≤ m) :
    (m:ℝ)*k*cutoff N (3*D) ≤ cutoff N (2*D-3) := by
  have hp := h.pos
  have hd := h.degree
  have he : (m:ℝ)*k ≤ (N:ℝ)^3*(N:ℝ)^D := by
    have ha : (m:ℝ)^2 ≤ (N:ℝ)^3 := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_le.mpr hm) 2).trans ?_
      rw [Nat.cast_mul,mul_pow,show 3=2+1 from rfl,pow_succ]
      exact mul_le_mul_of_nonneg_left h.width (sq_nonneg _)
    rw [cutoff,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hk
    exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
      (by rw [← mul_assoc,← sq]; exact mul_le_mul_of_nonneg_right ha (by positivity))
  refine (mul_le_mul_of_nonneg_right he (by unfold cutoff; positivity :
    0 ≤ cutoff N (3*D))).trans_eq ?_
  rw [cutoff,cutoff,show 3*D = 3+D+(2*D-3) by omega,pow_add,pow_add]
  field_simp

end LinearCycles.Sites
end
