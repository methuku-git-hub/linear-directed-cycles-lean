module

public import LinearCycles.Centers
public import LinearCycles.SlowKernel

/-! Finite parameter choices for sampling at the fixed scale in Section 10. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open Finset Real DirectedCycles Law Kernel Kernel.Prune
open scoped Classical

theorem tail_budget {L τ B ρ : ℝ} (hl : 100 ≤ L) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hb : 0 < B) (hp : 0 < ρ) (ha : 200*L*(B*ρ) ≤ τ^4) :
    sampleTail B ρ (τ^2) ≤ 1/48 ∧ 5*exp L*exp L*sampleTail B ρ (τ^2) ≤ 1/4 := by
  let E := (τ^2)^2 / (4*(4*(B*ρ)+B*ρ*τ^2))
  have hL : 0 < L := by linarith
  have he : 10*L ≤ E := by
    unfold E
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (show τ^2 ≤ 1 by nlinarith)
      (show 0 ≤ L*B*ρ by positivity)
    linarith
  have hh : 100 ≤ exp (E - (L+L)) := by linarith [add_one_le_exp (E-(L+L))]
  have h : 100 ≤ exp E := hh.trans (exp_le_exp.mpr (by linarith))
  change 2 * exp (-E) ≤ _ ∧ 5*exp L*exp L*(2*exp (-E)) ≤ _
  rw [exp_neg]
  constructor
  · rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos E)]; linarith
  rw [mul_assoc 5,← exp_add,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (exp_pos E)]
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at hh
  linarith [exp_pos (L+L)]

theorem scale_budget {L τ m : ℝ} (hl : 100 ≤ L) (ht : 0 < τ) (hm : 0 < m)
    (ht' : 400 / τ^8 ≤ L) :
    200*L*(m^2 * L^5 * (2 * (m^2*L^10)⁻¹ * (τ^4)⁻¹)) ≤ τ^4 := by
  have hL : 0 < L := by linarith
  have hh : 400 ≤ L^4*τ^8 := (div_le_iff₀ (by positivity)).mp
    (ht'.trans (le_self_pow₀ (by linarith) (by decide : (4:ℕ) ≠ 0)))
  field_simp
  linarith

variable {V : Type} [Fintype V] {X : Digraph V} {K : Kernel V}

theorem centers_at_scale {τ L : ℝ} {r : ℕ} (e : V) (ht : VertexTransitive X)
    (hk : Stochastic X K) (hr : 1 ≤ r) (hg : Span X r K)
    (hτ : 0 < τ) (hs : τ ≤ 1/4) (hl : 100 ≤ L) (hτ' : 400/τ^8 ≤ L)
    (hvol : growth (undirected X) e (12*r) ≤ L)
    (hm : ∀ a b, K a b ≤ ((10*r : ℝ)^2 * L^10)⁻¹)
    (he : ∀ a, badMiddle K ((10*r : ℝ)^2 * L^10) a ≤ 1/L) :
    let D := (10*r : ℝ)^2 * L^10
    let B := (10*r : ℝ)^2 * L^5
    ∃ T R Z, Pruned X (Q K) τ T R ∧ Centers K D τ B T R X Z := by
  let D := (10*r : ℝ)^2 * L^10
  let B := (10*r : ℝ)^2 * L^5
  let ρ := 2*D⁻¹*(τ^4)⁻¹
  have hL : 1 ≤ L := by linarith
  have hL' : 0 < L := by linarith
  have hm' : (1:ℝ) ≤ 10*r := by
    have hh : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hD : 0 < D := by unfold D; positivity
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm') (one_le_pow₀ hL)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have h₄ : τ^4 ≤ 1 := pow_le_one₀ hτ.le (by linarith)
  have hξ : 3*(1/L) ≤ τ^4 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hL']
    have hu := (div_le_iff₀ (by positivity : 0 < τ^8)).mp hτ'
    have hh : τ^8 ≤ τ^4 := pow_le_pow_of_le_one hτ.le (by linarith) (by decide)
    linarith [mul_le_mul_of_nonneg_left hh hL'.le]
  obtain ⟨T,R,hT,_,hb⟩ := center_triples (M := fun _ _ _ => False)
    ht hk hD he (by intro; simp) (by intro; simp [excludedMass]; positivity) hτ hs hξ
  have hmax (a b : V) : K a b ≤ ρ := by
    refine (hm a b).trans ?_
    change D⁻¹ ≤ _
    unfold ρ
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₄ (inv_pos.mpr hD).le,inv_pos.mpr hD]
  have hv (n : ℕ) (hn : n ≤ 12*r) : ((around X n e).card : ℝ) ≤ exp L := by
    rw [around,card_ball,← log_le_iff_le_exp (Nat.cast_pos.mpr (relationBall_card_bounds (undirected X) e n).1)]
    exact (growth_mono _ _ hn).trans hvol
  obtain ⟨h₁,h₂⟩ := tail_budget hl hτ (by linarith) (zero_lt_one.trans_le hB) hρ
    (scale_budget hl hτ (zero_lt_one.trans_le hm') hτ')
  have hh : 5 * ((around X (12*r) e).card : ℝ) * (around X (6*r) e).card *
      sampleTail B ρ (τ^2) ≤ 1/4 := by
    have hs' : 0 ≤ sampleTail B ρ (τ^2) := by unfold sampleTail; positivity
    refine le_trans ?_ h₂
    gcongr
    · exact hv _ le_rfl
    exact hv _ (by omega)
  obtain ⟨Z,hZ⟩ := sample_centers (D := D) ht hk e hr hg hτ hB hρ hT hmax hb h₁ hh
  exact ⟨T,R,Z,hT,hZ⟩

end LinearCycles
end
