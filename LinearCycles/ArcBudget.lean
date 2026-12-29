module

public import LinearCycles.ReserveScale

/-! At large scale each of the two pair constraints uses at most a ten-millionth of the activation probability. The same estimate holds for the normalized failure test. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Real Filter Guards
variable {N r : ℕ} {γ γ₀ τ ξ : ℝ}

def pairCap (N : ℕ) := (N:ℝ)^(-(4:ℝ)/10)

structure ArcBudget (N : ℕ) : Prop where
  pos : 0 < (N:ℝ)
  watch : 20*10^7*(watchCap N*firstRate N) ≤ 1
  contact : 40*10^7*(turnCap N*rawCap N) ≤ pairCap N

theorem arc_budget : ∀ᶠ N in atTop, ArcBudget N := by
  filter_upwards [eventually_ge_atTop 1,
    scale_compare (20*10^7) (by norm_num : (1:ℝ)/10 + -89/100 < 0),
    scale_compare (40*10^7) (by norm_num : (13:ℝ)/1000 + -98/100 < -4/10)] with N h h₁ h₂
  have hn : 0 < (N:ℝ) := by exact_mod_cast h
  rw [rpow_add hn,rpow_zero] at h₁
  rw [rpow_add hn] at h₂
  exact ⟨hn,h₁,h₂⟩

variable (a : ArcBudget N) {w : ℝ}
include a

theorem ArcBudget.flag_rate (hw : 0 ≤ w) :
    2*(w*watchCap N)*firstRate N/(1/10) ≤ w/10^7 := by
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left a.watch hw]

theorem ArcBudget.contact_rate (hw : 0 ≤ w) :
    2*(w*(20*turnCap N))*rawCap N/pairCap N ≤ w/10^7 := by
  have hp := a.pos
  rw [div_le_div_iff₀ (by unfold pairCap; positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left a.contact hw]

omit a in
theorem miss_rate (ht : τ ≤ 1/10^40) (hw : 0 ≤ w) {d : ℝ} (hd : 0 < d) :
    w * (8*τ*d) / (d/10^28) ≤ w/10^7 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hw) hd.le
  linarith only [h,mul_nonneg hw hd.le]

end LinearCycles.Sampling
end
