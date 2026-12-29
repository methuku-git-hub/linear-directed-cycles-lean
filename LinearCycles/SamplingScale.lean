module

public import LinearCycles.PassageCenters
public import LinearCycles.ScalePower

/-! The sampling parameters at the growing scale. The independent arc rates even after multiplication by the scale remain admissible. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Real Filter Tests Prune
variable {γ γ₀ τ ξ : ℝ} {N : ℕ}

def arcRate (γ₀ : ℝ) (N : ℕ) := γ₀ / N
def massScale (γ₀ : ℝ) (N : ℕ) := (N:ℝ)^101 / γ₀
def degreeScale (N : ℕ) := (N:ℝ)^100
def offerSize (N : ℕ) := (⌊(N:ℝ)^((1:ℝ)/1000)⌋₊:ℝ)

structure SamplingScale (γ γ₀ τ ξ : ℝ) (N : ℕ) : Prop where
  large : 200 ≤ N
  pos : 0 < γ₀
  center : 1 ≤ massScale γ₀ N
  mask : 16*(1/(N:ℝ)^((1:ℝ)/100)) ≤ ξ
  rare : 4*(arcRate γ₀ N*N)*(massScale γ₀ N)^2 ≤ exp ((N:ℝ)^γ)
  sample : 200*(N:ℝ)^7*(massScale γ₀ N*(2*(exp ((N:ℝ)^γ))⁻¹*(τ^4)⁻¹)) ≤ τ^4

theorem sampling_scale (hg : 0 < γ) (hp : 0 < γ₀) (ht : 0 < τ) (hx : 0 < ξ) :
    ∀ᶠ N in atTop, SamplingScale γ γ₀ τ ξ N := by
  have hm := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (16/ξ))
  filter_upwards [eventually_ge_atTop 200,hm,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop γ₀),
    exp_power hg (4/γ₀) 202,exp_power hg (400/(γ₀*τ^8)) 108] with N hn h₁ h₂ ha hb
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN' : 0 < (N:ℝ) := by linarith
  refine ⟨hn,hp,?_,?_,?_,?_⟩
  · rw [massScale,le_div_iff₀ hp,one_mul]
    exact h₂.trans (le_self_pow₀ hN (by decide))
  · change 16/ξ ≤ (N:ℝ)^((1:ℝ)/100) at h₁
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hx).mp h₁
  · refine le_trans (le_of_eq ?_) ha
    unfold arcRate massScale
    field_simp
  unfold massScale
  field_simp at hb ⊢
  convert hb using 1
  ring

namespace SamplingScale
variable (h : SamplingScale γ γ₀ τ ξ N)
include h

theorem one : 1 ≤ (N:ℝ) := by exact_mod_cast (by have := h.large; omega : 1 ≤ N)
theorem positive : 0 < arcRate γ₀ N := div_pos h.pos (by linarith [h.one])
theorem degree : arcRate γ₀ N * massScale γ₀ N = degreeScale N := by
  have hp := h.pos
  have hn : 0 < (N:ℝ) := by linarith [h.one]
  unfold arcRate massScale degreeScale
  field_simp

theorem offers : 1 ≤ offerSize N ∧ offerSize N ≤ N := by
  have hn := h.one
  constructor
  · unfold offerSize
    exact_mod_cast (Nat.le_floor (by simpa only [Nat.cast_one] using one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/1000)) :
      1 ≤ ⌊(N:ℝ)^((1:ℝ)/1000)⌋₊)
  exact (Nat.floor_le (by positivity)).trans ((rpow_le_rpow_of_exponent_le hn
    (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq (rpow_one _))

end SamplingScale

end LinearCycles.Sampling
end
