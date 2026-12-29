module

public import LinearCycles.ContactBurden

/-! At a sufficiently large common scale the three reasons for discarding turns cost less than a ten-trillionth of the degree. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Sampling
open DirectedCycles Finset Kernel Law
open scoped Classical

variable {V I A B C : Type} [Fintype V] [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  {X : Digraph V} {K L H : Kernel V} {u v : V} {b c : ℝ}

open Allocation Tests Tour Real
variable {N : ℕ} {A₀ : Finset (Arc V)} {j : Arc V}
  {q t : Turn V} {Y : Turn V → V → ℝ} {D : ℝ}
open Filter

structure PartnerScale (N : ℕ) : Prop where
  pos : 0 < (N:ℝ)
  large : 10^15 ≤ degreeScale N
  ratio : 10^15*pairCap N ≤ partnerRate N

theorem partner_scale : ∀ᶠ N in atTop, PartnerScale N := by
  filter_upwards [eventually_ge_atTop (10^15:ℕ),
    scale_compare (10^15) (by norm_num : -(4:ℝ)/10 < -15/100)] with N hn hr
  have h : (10:ℝ)^15 ≤ N := by exact_mod_cast hn
  exact ⟨by linarith,h.trans (le_self_pow₀ (by linarith) (by decide)),hr⟩

variable (a : PartnerScale N)
include a
theorem PartnerScale.positive : 0 < partnerCap N := by
  have := a.pos
  unfold partnerCap partnerRate degreeScale
  positivity

theorem PartnerScale.total :
    1 + degreeScale N/10^28 + pairCap N * degreeScale N^2 / partnerCap N ≤
      degreeScale N/10^14 := by
  have hi : pairCap N * degreeScale N^2 / partnerCap N ≤ degreeScale N/10^15 := by
    rw [div_le_div_iff₀ a.positive (by norm_num),partnerCap]
    linarith only [mul_le_mul_of_nonneg_right a.ratio (sq_nonneg (degreeScale N))]
  linarith only [hi,a.large]

end LinearCycles.Sampling
end
