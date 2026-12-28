module

public import LinearCycles.GuardStop
public import LinearCycles.SiteSizes
public import LinearCycles.MarkScale

/-! The transport exponent and the mark gain at the polynomial scales in the two disclosure experiments. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Guards
open Law Finset Real
open scoped Classical

variable {V I ι ν : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    {P : ∀ i, Law (Ω i)} {ρ δ b t L U M : ℝ} {N K D j n : ℕ}
    {Y Z : Finset V} {i : ι}

open Sites Pieces Filter
variable {F₀ D₂ J₀ B k l : ℕ} {η : ℝ}

theorem power_pay (hn : 200 ≤ N) (h : k+1 ≤ l) :
    192*(N:ℝ)^k ≤ (N:ℝ)^l := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 1 ≤ (N:ℝ) := by linarith
  refine le_trans ?_ (pow_le_pow_right₀ hp h)
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem disclosure_tail (hn : 200 ≤ N) (hd : 2*k+241 ≤ l) :
    2 * exp (-(cutoff N k ^ 2 / (96*(N:ℝ)^110*(N:ℝ)^110*cutoff N l))) ≤ exp (-((N:ℝ)^20)) := by
  have hu : (200:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have he : 2*(N:ℝ)^20 ≤ cutoff N k ^ 2 / (96*(N:ℝ)^110*(N:ℝ)^110*cutoff N l) := by
    have hh := power_pay (k := 2*k+240) hn hd
    rw [pow_add,mul_comm (2:ℕ),pow_mul] at hh
    unfold cutoff
    rw [le_div_iff₀ (by positivity)]
    field_simp
    convert hh using 1
    ring
  have hh := add_one_le_exp ((N:ℝ)^20)
  have hv : 1 ≤ (N:ℝ)^20 := one_le_pow₀ (by linarith)
  refine (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ exp ((N:ℝ)^20)) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

theorem mark_saving (hn : 200 ≤ N) (hf : 30 ≤ F₀) (hd : B ≤ N^2) :
    3 * (2*((B:ℝ)*N)*(N:ℝ)^110/markFactor N F₀) ≤ cutoff N F₀ / 2 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hB : (B:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast hd
  refine le_trans (b := 3*(2*((N:ℝ)^2*N)*(N:ℝ)^110/markFactor N F₀)) ?_ ?_
  · have hm : 0 < markFactor N F₀ := by unfold markFactor; positivity
    gcongr
  have he := power_pay hn (by omega : 113+F₀+1 ≤ 5*F₀)
  rw [pow_add] at he
  unfold markFactor cutoff
  field_simp
  nlinarith only [he,show 0 ≤ (N:ℝ)^113*(N:ℝ)^F₀ by positivity]

end LinearCycles.Guards
end
