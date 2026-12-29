module

public import LinearCycles.ChooseOffers
public import LinearCycles.ListHeight
public import LinearCycles.ReserveScale

/-! An intermediate power dominates the counting exponent and is absorbed by the offer sample size after the allocation rank has been fixed. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Real Filter Cascade
variable {N k n : ℕ}

def rootRate (N : ℕ) := (N:ℝ)^((1:ℝ)/2000)
def rootDegree (N : ℕ) := 4*(3*N^100)

structure WitnessScale (N k : ℕ) : Prop where
  large : 10^24 ≤ (N:ℝ)
  rate : 1 ≤ rootRate N
  span : 3*(3*10^12+(rootDegree N:ℝ)) ≤ exp (rootRate N)
  slack : Slack (offerSize N) (20*rootRate N) k
  resize : 20*rootRate N * ((N^15:ℕ):ℝ) ≤ (N:ℝ)^20

theorem witness_scale (k : ℕ) (hk : 0 < k) : ∀ᶠ N in atTop, WitnessScale N k := by
  have hh := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hh.eventually (eventually_ge_atTop (10^24)),
    exp_power (by norm_num : (0:ℝ) < 1/2000) (10^14) 100,
    scale_compare (10^32*(k:ℝ)^2) (by norm_num : (1:ℝ)/2000 < 1/1000)] with N hN he hs
  change (10:ℝ)^24 ≤ N at hN
  have h₁ : (1:ℝ) ≤ N := by linarith
  have hr : 1 ≤ rootRate N := Real.one_le_rpow h₁ (by norm_num)
  refine ⟨hN,hr,?_,⟨by linarith,hk,?_⟩,?_⟩
  · have hm : 1 ≤ (N:ℝ)^100 := one_le_pow₀ h₁
    unfold rootDegree rootRate
    push_cast
    linarith only [hm,he]
  · have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold offerSize
    have hy := Nat.lt_floor_add_one ((N:ℝ)^((1:ℝ)/1000))
    have hx := one_le_mul_of_one_le_of_one_le hr (show (1:ℝ) ≤ (k:ℝ)^2 from one_le_pow₀ ht)
    unfold rootRate at hx ⊢
    linarith only [hs,hy,hx]
  have ht : rootRate N ≤ (N:ℝ) := by
    simpa only [rootRate,rpow_one] using rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ)/2000 ≤ 1)
  rw [Nat.cast_pow]
  calc
    _ ≤ (N:ℝ)*(N:ℝ)*(N:ℝ)^15 := by gcongr; linarith
    _ = (N:ℝ)^17 := by ring
    _ ≤ _ := pow_le_pow_right₀ h₁ (by decide)

end LinearCycles.Sampling
end
