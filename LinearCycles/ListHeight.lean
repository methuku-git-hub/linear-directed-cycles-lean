module

public import LinearCycles.DegreeFamily
public import LinearCycles.SamplingScale

/-! Choose the list-counting exponent after the tuple length. The degree is a hundredth power and absorbs the full rank cost. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Filter Real Tests
variable {γ γ₀ τ ξ : ℝ} {N k n : ℕ}

def height (N : ℕ) := (N:ℝ)^15

structure ListHeight (γ γ₀ : ℝ) (N n : ℕ) : Prop where
  big : 10^18 ≤ height N
  coverage : 2*10^9*height N ≤ exp ((N:ℝ)^γ)/20
  mass : massScale γ₀ N ≤ exp ((N:ℝ)^γ)
  enough : 10^12*height N * (50000*((2*n+4:ℕ):ℝ)^2 * (8*height N+4)) ≤ degreeScale N
  margin : 2*height N + 8*height N ≤ (N:ℝ)^20

theorem list_height (hg : 0 < γ) (n : ℕ) :
    ∀ᶠ N in atTop, ListHeight γ γ₀ N n := by
  let c := (10:ℝ)^12 * 50000 * ((2*n+4:ℕ):ℝ)^2 * 12
  have hh := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hh.eventually (eventually_ge_atTop (10^18)),
    hh.eventually (eventually_ge_atTop c),exp_power hg (40*10^9) 15,
    exp_power hg (1/γ₀) 101] with N hN hc hd hm
  change (10:ℝ)^18 ≤ N at hN
  change c ≤ (N:ℝ) at hc
  have h₁ : (1:ℝ) ≤ N := by linarith
  have h₂ : (N:ℝ) ≤ height N := le_self_pow₀ h₁ (by decide)
  refine ⟨hN.trans h₂,by unfold height; linarith only [hd],?_,?_,?_⟩
  · unfold massScale
    rwa [one_div,inv_mul_eq_div] at hm
  · have he : 8*height N+4 ≤ 12*height N := by linarith
    calc
      _ ≤ 10^12*height N * (50000*((2*n+4:ℕ):ℝ)^2 * (12*height N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity))
          (by unfold height; positivity)
      _ = c * (N:ℝ)^30 := by unfold height c; ring
      _ ≤ (N:ℝ) * (N:ℝ)^30 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (N:ℝ)^31 := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ h₁ (by decide : 31 ≤ 100)
  refine le_trans (b := (N:ℝ)^16) ?_ (pow_le_pow_right₀ h₁ (by decide))
  unfold height
  rw [pow_succ' (N:ℝ) 15]
  linarith only [mul_le_mul_of_nonneg_right (show (10:ℝ) ≤ N by linarith)
    (show 0 ≤ (N:ℝ)^15 by positivity)]

theorem ListHeight.scales (h : ListHeight γ γ₀ N n) (a : SamplingScale γ γ₀ τ ξ N) :
    ListScale (2*n+4) (arcRate γ₀ N) (massScale γ₀ N) (height N) :=
  ⟨by omega,h.big,a.positive,zero_lt_one.trans_le a.center,h.enough.trans_eq a.degree.symm⟩

end LinearCycles.Sampling
end
