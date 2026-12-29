module

public import LinearCycles.ListInteraction

/-! Subpower costs of the end-set term and the scale used for summing shared proposals. -/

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

structure MixedScale (A : ℝ) (N : ℕ) : Prop where
  moment : MomentScale A N
  cost : scaleCost (topIndex N) ≤ (N:ℝ)
  ends : 2 * listCap A (topIndex N) * scaleCost (topIndex N)^3 * endCount N * pinCap N ≤
    dust N * light N

theorem mixed_scale (ha : 2 ≤ A) : ∀ᶠ N in atTop, MixedScale A N := by
  have hp : 0 < A := by linarith
  filter_upwards [moment_scale ha,scaled_linear 1 zero_le_one 1,
    scaled_power (by norm_num : (0:ℝ) < 4/10000) (8*(1+A)*A) (by positivity) 4] with N hn hc he
  simp only [one_mul,pow_one] at hc
  refine ⟨hn,(overhead_large _).2.trans hc,?_⟩
  have hN : 0 < (N:ℝ) := by linarith only [hn.large]
  let H := topIndex N
  have ht : (H:ℝ) ≤ overhead H := (le_add_of_nonneg_left zero_le_one).trans (overhead_large _).1
  have hu := mul_le_mul ht (pow_le_pow_left₀ (scale_pos H).le (overhead_large H).2 3)
    (by have := scale_pos H; positivity) ((Nat.cast_nonneg _).trans ht)
  have hv : 2*listCap A H * scaleCost H ^ 3 ≤ (N:ℝ)^((4:ℝ)/10000) := by
    refine le_trans ?_ he
    change _ ≤ 8*(1+A)*A * overhead H ^ 4
    unfold listCap
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 8*(1+A)*A)]
  unfold endCount pinCap dust light
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity :
    0 ≤ (N:ℝ)^((1:ℝ)/10000))) (by positivity : 0 ≤ (N:ℝ)^(-(1:ℝ)/1000))).trans_eq ?_
  rw [← rpow_add hN,← rpow_add hN,← rpow_add hN]
  norm_num

theorem listCap_nn (ha : 2 ≤ A) (H : ℕ) : 0 ≤ listCap A H := by
  have hp : 0 < A := by linarith
  unfold listCap
  positivity

theorem MixedScale.product (hn : MixedScale A N) (hp : 0 ≤ p)
    (ht : p * dust N ≤ θ) (hh : h ≤ topIndex N) :
    endCount N * listCap A (topIndex N) * (2*p*pinCap N * scaleCost (topIndex N)) ≤
      θ * psi h ^ 4 * light N := by
  have hu := (psi_range (u := topIndex N)).1
  have hx : 0 ≤ light N := by unfold light; positivity
  have hd : 0 ≤ dust N := by unfold dust; positivity
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn.ends hp)
    (pow_nonneg hu.le 4)
  have he := mul_le_mul ht (pow_le_pow_left₀ hu.le
    (psi_anti (Nat.cast_nonneg _) (Nat.cast_le.mpr hh)) 4)
      (pow_nonneg hu.le _) ((mul_nonneg hp hd).trans ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hx)
  refine le_trans (b := p * (2 * listCap A (topIndex N) * scaleCost (topIndex N)^3 *
    endCount N * pinCap N) * psi (topIndex N) ^ 4) ?_ (hw.trans_eq (by ring))
  have hc := scale_cancel (topIndex N)
  apply le_of_eq
  linear_combination -(endCount N * listCap A (topIndex N) * (2*p*pinCap N * scaleCost (topIndex N))) * hc

end Scheme

end LinearCycles.ListChoice
end
