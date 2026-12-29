module

public import LinearCycles.LossPowers

/-! The actual family tangent weights pass the local rejection test with budget one tenth of the spare activation mass plus the small additive allowance. -/

@[expose] public section
noncomputable section
namespace LinearCycles.ListChoice
open Finset Real Law
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
  {n k : ℕ} {b μ r M : ℝ}

namespace Scheme
variable {D : Lists I V Ω} {S : Scheme V} {a b : V × V} {q : Item Ω}
    {v z : V} {h N : ℕ} {c φ θ M : ℝ} {s : State I V Ω}
variable {Z : V × V → ℕ → ℝ} {W : Item Ω → ℝ}
variable {B : Board V} {X : Item Ω → ℝ}
open Lists
variable {T : I → V → ℝ} {p : ℝ}
variable {i j : I} {U : Finset (Item Ω)} {w : I → ℝ} {y ρ : ℝ} {τ : I → ℝ}
  {L : Places I V} {d K B₁ : ℕ}
variable (hs : S.LossScale N K B₁ d)

namespace LossScale
include hs

theorem exponent_bound {x : ℝ} (hx : 0 ≤ x) :
    exponent N ≤ rejectionBudget N (trialRate N B₁) x / (2*(2^2*trialRate N (d/2))) := by
  have hp := hs.rate (d/2)
  have hh := rate_gap (d := d/2) (m := B₁+300) (b := 12) hs.charge.four hs.sparse
  have he : trialRate N (B₁+300) = trialRate N B₁ * trialRate N 300 := by
    simp [trialRate,pow_add,mul_comm]
  rw [he] at hh
  refine (le_div_iff₀ (by positivity)).mpr (le_trans ?_
    (budget_min hs.charge.pos (hs.rate B₁) hx).2)
  unfold exponent
  linarith only [hh,mul_nonneg (by positivity : 0 ≤ (N:ℝ)^12) hp.le]

theorem mean_bound {t x : ℝ} (ht : t ≤ trialRate N 400) (hx : 0 ≤ x) (hu : x ≤ 1) :
    trialRate N B₁ * t + (trialRate N B₁)^2 * (N:ℝ)^43 * x ≤
      rejectionBudget N (trialRate N B₁) x / 10 := by
  have hp := hs.rate B₁
  have hh := mul_le_mul_of_nonneg_left (ht.trans hs.high_power) hp.le
  have h₁ := mul_le_mul_of_nonneg_left hs.small hp.le
  have h₂ := mul_le_of_le_one_right
    (by positivity : 0 ≤ trialRate N B₁ ^ 2 * (N:ℝ)^43) hu
  linarith only [hh,h₁,h₂,(budget_min hs.charge.pos hp hx).2]

theorem test [Fintype V] (hl : L.Located D N) (ht : D.Pins T N) (hB : B.Admissible)
    (hu : 1 ≤ B.unit*(N:ℝ)^12) (hc : S.Affordable D B s.item N)
    (hp : PremiumCap D s T (trialRate N B₁) y τ N K)
    (hρ : StrongCap D s (trialRate N (d/2+K))) (a : V × V) :
    D.RejectionTest L T N (trialRate N B₁) y τ a.1 (S.familyWeight D B s.item a)
      (rejectionBudget N (trialRate N B₁) (S.share D B s.item a)) (trialRate N (d/2)) := by
  have hW (q : Item Ω) : 0 ≤ s.item q := s.nonneg _ _
  have hh := share_range hB hW S D a
  have hu' := budget_min hs.charge.pos (hs.rate B₁) hh.1
  refine ⟨family_nn hB hW S D a,fun _ hw => family_scope hl hw,
    fun i => (family_cap hc hB hs.charge.pos hu (hs.rate _).le hρ a i).trans hs.peak,
    hs.rate _,hu'.1.trans_le hu'.2,hs.exponent_bound hh.1,?_⟩
  rw [family_total]
  exact hs.mean_bound (hs.rare (chance_total ht hc hB hs.charge.pos hu hp a)) hh.1 hh.2

end LossScale
end Scheme

end LinearCycles.ListChoice
end
