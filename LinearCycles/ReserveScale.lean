module

public import LinearCycles.SamplingScale
public import LinearCycles.GuardWindows

/-! The powers used to budget reservations in both experiments. They depend only on the common scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Real Filter Guards
variable {N r : ℕ} {γ γ₀ τ ξ : ℝ}

def turnCap (N : ℕ) := (N:ℝ)^((13:ℝ)/1000)
def markCap (N : ℕ) := (N:ℝ)^((12:ℝ)/1000)
def watchCut (N : ℕ) := (N:ℝ)^(-(8:ℝ)/100)
def residualCap (N : ℕ) := (N:ℝ)^(-(6:ℝ)/100)
def firstRate (N : ℕ) := (N:ℝ)^(-(89:ℝ)/100)
def watchCap (N : ℕ) := (N:ℝ)^((1:ℝ)/10)
def rawCap (N : ℕ) := (N:ℝ)^(-(98:ℝ)/100)

theorem scale_compare (c : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ N : ℕ in atTop, c*(N:ℝ)^a ≤ (N:ℝ)^b := by
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop c)] with N hN h'
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : c ≤ (N:ℝ)^(b-a) := h'
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (N:ℝ)^a)).trans_eq
    (by rw [← rpow_add hp,sub_add_cancel])

structure ReserveScale (N : ℕ) : Prop where
  large : 200 ≤ N
  card : 20*turnCap N ≤ watchCap N*watchCut N
  raw : 64*(1/N:ℝ)*turnCap N ≤ rawCap N
  first : 2*rawCap N ≤ watchCut N*firstRate N
  offer : 10^10*markCap N ≤ (N:ℝ)
  second : 10^10*offerSize N*residualCap N ≤ siteLimit N

theorem reserve_scale : ∀ᶠ N in atTop, ReserveScale N := by
  filter_upwards [eventually_ge_atTop 200,
    scale_compare 20 (by norm_num : (13:ℝ)/1000 < 1/10 + -8/100),
    scale_compare 64 (by norm_num : (13:ℝ)/1000 < -98/100 + 1),
    scale_compare 2 (by norm_num : (-98:ℝ)/100 < -8/100 + -89/100),
    scale_compare (10^10) (by norm_num : (12:ℝ)/1000 < 1),
    scale_compare (10^10) (by norm_num : (1:ℝ)/1000 + -6/100 < -(1/20))] with N hn hc hr hf ho hs
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨hn,?_,?_,?_,?_,?_⟩
  · rw [rpow_add hp] at hc
    exact hc
  · rw [rpow_add hp,rpow_one] at hr
    rw [mul_one_div,div_mul_eq_mul_div,div_le_iff₀ hp]
    exact hr
  · rw [rpow_add hp] at hf
    exact hf
  · rwa [rpow_one] at ho
  · rw [rpow_add hp,rpow_neg hp.le,← mul_assoc] at hs
    have h : offerSize N ≤ (N:ℝ)^((1:ℝ)/1000) := Nat.floor_le (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
      (by unfold residualCap; positivity : 0 ≤ residualCap N)) hs

end LinearCycles.Sampling
end
