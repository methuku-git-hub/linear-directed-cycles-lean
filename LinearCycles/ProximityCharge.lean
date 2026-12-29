module

public import LinearCycles.EndVicinity

/-! Estimate a weighted site charge by a uniform cap and a much smaller cap at sites far from the given family. -/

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
variable {x : Proposals Ω} {R U : Retained V}
    {r : Key V → ℝ} {Z' : V × V → ℕ → ℝ}
    {β : Key V}
variable {P : Law (Proposals Ω)} {Y : Proposals Ω → V × V → ℕ → ℝ}
  {F : Proposals Ω → Key V → ℝ}
  {B' : Board V} {H : Finset (I × I)} {t : State I V Ω} {f : ∀ i, Ω i}
variable {A C u : ℝ} {J : Finset (V × V)} {E : Finset V}
open Pieces (psi)
variable {G : Key V → Proposals Ω → ℝ} {m : Proposals Ω → ℝ}
    {Λ : ∀ i, Law (Option (Ω i))}
    {j₀ : Key V}
variable {l J₀ H₀ w₀ : ℕ} {ι κ : Key V}
variable {b₁ b₂ : Key V → V → ℝ} {H₁ H₂ : Item Ω → Retained V}
    {r₁ : Item Ω → ℝ}
variable {j₁ j₂ : Key V} {Y₁ : Finset (Key V)} {c₁ : Key V → ℝ}
    {g₁ : V → ℝ} {s₀ n₀ : ℕ}
variable {Q : Item Ω → Retained V} {v₀ : V} {t₀ : ℝ}
variable {ℓ : ℕ}
open Filter
variable [Fintype V]
variable {g₂ : V → ℝ} {x₀ y₀ : V}
variable {q' : Item Ω}

variable {e : ℝ}

omit [DecidableEq I]
omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem LocalVector.scaled (hb : S.LocalVector D g₁ y₀ h) :
    scaleCost S.height ≤ psi h ^ 4 * scaleCost S.height ^ 3 := by
  have hh := pow_le_pow_left₀ psi_range.1.le
    (psi_anti (Nat.cast_nonneg _) (Nat.cast_le.mpr hb.upper)) 4
  have hp := scale_pos S.height
  refine le_trans (b := psi S.height ^ 4 * scaleCost S.height ^ 3) ?_
    (mul_le_mul_of_nonneg_right hh (by positivity))
  have hu := scale_cancel S.height
  linarith only [congrArg (fun a => a * scaleCost S.height) hu]

omit [Fintype I] [∀ i, Fintype (Ω i)] in
theorem LocalVector.aggregate (hb : S.LocalVector D g₁ y₀ h)
    (hu : 0 ≤ u)
    (hs : ∀ v, g₁ v ≠ 0 → S.metric.dist y₀ v ≤ 4*S.height → g₂ v ≤ u) :
    (∑ v, g₁ v * g₂ v) ≤ scaleCost S.height * u := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb.mass.trans (scale_mono hb.upper)) hu)
  rw [Finset.sum_mul]
  refine sum_le_sum fun v _ => ?_
  by_cases he : g₁ v = 0
  · rw [he,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hs v he ((hb.support _ he).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb.upper) (by norm_num)))) (hb.nn _)

theorem Prepared.near_charge (hrd : S.Prepared D B W Λ A N p θ)
    (hf : S.FewEnds D N) (hu : 0 ≤ u) (he : 0 ≤ e) (hg : ∀ v, g₂ v ≤ u)
    (hd : ∀ v, (∀ z ∈ D.ends i, S.horizon < S.metric.dist v z) → g₂ v ≤ e) (q : Item Ω) :
    (∑ v, S.listVector D B W q v * g₂ v) ≤
      (1+A)*(endCount N * (scaleCost S.height ^ 3*u)) + (N:ℝ)^2 * (scaleCost S.height * e) := by
  let w := fun y => if S.nearEnd D i y then scaleCost S.height ^ 3 * u else 0
  have hp := scale_pos S.height
  have ha : 0 < A := by linarith only [hrd.geo.growth.large]
  have hn v : 0 ≤ w v := by unfold w; split <;> positivity
  have hm : (∑ y ∈ D.foot q, w y) ≤ endCount N * (scaleCost S.height ^ 3 * u) := by
    unfold w
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hf q i) (by positivity)
  rw [list_sources]
  simp only [Finset.sum_mul]
  rw [sum_comm]
  refine (hrd.source_sum (f := fun b => ∑ v, b v * g₂ v) hn
    (mul_nonneg hp.le he) ?_ q).trans (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) le_rfl)
  intro b y h hb
  unfold w
  split
  next =>
    rw [← mul_assoc]
    exact le_add_of_le_of_nonneg ((hb.aggregate hu (fun v _ _ => hg v)).trans
      (mul_le_mul_of_nonneg_right hb.scaled hu)) (mul_nonneg hp.le he)
  next hy =>
    rw [mul_zero,zero_add]
    refine hb.aggregate he fun v _ hv => hd v (fun z hz => lt_of_not_ge fun he' => ?_)
    exact hy ⟨z,hz,by linarith only [hv,he',S.metric.triangle y v z]⟩

end Scheme

end LinearCycles.ListChoice
end
