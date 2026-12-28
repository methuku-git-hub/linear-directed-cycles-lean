module

public import LinearCycles.LargeForward

/-! Uniform sampling at an arbitrary walk scale, with a fixed
exceptional mass and an optional invariant exclusion mask. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Kernel Real
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {e : V} {u r : ℕ}

open Prune Finset Law
variable {K : Kernel V} {L τ ξ D B : ℝ} {M : Mask V}

structure Diffuse (X : Digraph V) (e : V) (r : ℕ) (K : Kernel V) (D L ξ : ℝ) : Prop where
  steps : 1 ≤ r
  scale : 100 ≤ L
  positive : 0 < D
  st : Stochastic X K
  span : Span X r K
  volume : growth (undirected X) e (100*r) ≤ L
  smooth : ∀ a b, X a b → variation (two K) a b ≤ 1/10^4
  max_entry : ∀ a b, K a b ≤ D⁻¹
  middle : ∀ a, badMiddle K D a ≤ ξ

variable (h : Diffuse X e r K D L ξ)
include h

theorem Diffuse.ball_size (ht : VertexTransitive X) (v : V) (s : ℕ) (hs : s ≤ 100*r) :
    ((around X s v).card : ℝ) ≤ exp L := by
  rw [around,ball_rows (underlying_vt ht) _ v e,card_ball,← log_le_iff_le_exp
    (Nat.cast_pos.mpr (relationBall_card_bounds (undirected X) e _).1)]
  exact (growth_mono _ _ hs).trans h.volume

theorem Diffuse.centers (ht : VertexTransitive X) (hτ : 0 < τ) (hs : τ ≤ 1/4)
    (hξ : 3*ξ ≤ τ^4) (hB : 1 ≤ B)
    (hb : 200*L*(B*(2*D⁻¹*(τ^4)⁻¹)) ≤ τ^4)
    (hm : Invariant X M) (hl : ∀ a, excludedMass (Q K) M a ≤ ξ) :
    ∃ T E Z, Pruned X (Q K) τ T E ∧ (∀ a v b, M a v b → T a v b = 0) ∧
      Centers K D τ B T E X Z := by
  have hD := h.positive
  let ρ := 2*D⁻¹*(τ^4)⁻¹
  have hρ : 0 < ρ := by unfold ρ; positivity
  have h₄ : τ^4 ≤ 1 := pow_le_one₀ hτ.le (by linarith)
  have hmax (a b : V) : K a b ≤ ρ := by
    refine (h.max_entry a b).trans ?_
    unfold ρ
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₄ (inv_pos.mpr hD).le,inv_pos.mpr hD]
  obtain ⟨T,E,hT,hE,htm⟩ := center_triples ht h.st hD h.middle hm hl hτ hs hξ
  obtain ⟨ha,hb'⟩ := tail_budget h.scale hτ (by linarith) (zero_lt_one.trans_le hB) hρ hb
  have hv : 5 * ((around X (12*r) e).card : ℝ) * (around X (6*r) e).card *
      sampleTail B ρ (τ^2) ≤ 1/4 := by
    have hn : 0 ≤ sampleTail B ρ (τ^2) := by unfold sampleTail; positivity
    refine le_trans ?_ hb'
    gcongr
    · exact h.ball_size ht _ _ (by omega)
    exact h.ball_size ht _ _ (by omega)
  obtain ⟨Z,hZ⟩ := sample_centers (D := D) ht h.st e h.steps h.span hτ hB hρ hT hmax htm ha hv
  exact ⟨T,E,Z,hT,hE,hZ⟩

theorem Diffuse.cover (hc : Connected X) (ht : VertexTransitive X)
    (hτ : 0 < τ) (hs : τ ≤ 1/10^6) (hξ : 3*ξ ≤ τ^4)
    (hB : 1 ≤ B) (hBD : B ≤ D) (hbig : 2*10^9*L ≤ D/20)
    (hb : 200*L*(B*(2*D⁻¹*(τ^4)⁻¹)) ≤ τ^4)
    (hm : Invariant X M) (hl : ∀ a, excludedMass (Q K) M a ≤ ξ) :
    ∃ T E Z, Tests.Frame X r K D τ B T E Z ∧ (∀ a v b, M a v b → T a v b = 0) ∧
      Network X r τ B Z (arcWeight T Z e) ∧
      Region.Counted X r B L Z (arcWeight T Z e) (around X (3*r) e).card
        (decoder K D B E Z T e) := by
  obtain ⟨T,E,Z,hT,hE,hZ⟩ := h.centers ht hτ (by linarith) hξ hB hb hm hl
  have hh : 2*ξ + 16*τ^3 ≤ 1/10^5 := by
    linarith [pow_le_pow_left₀ hτ.le hs 3,pow_le_pow_left₀ hτ.le hs 4]
  have hB' := zero_lt_one.trans_le hB
  exact ⟨T,E,Z,⟨ht,h.st,h.span,hB',hτ,hs,hT,hZ⟩,hE,
    network hc ht hZ hT h.st hB' hτ hs h.smooth h.span hBD h.middle hh e,
    counted ht hZ hT h.st hB' hτ hs h.positive h.span e (reps_mass ht hT h.st h.positive
      h.middle hh) h.smooth (by linarith [h.scale]) hbig (h.ball_size ht e _ le_rfl) hBD⟩

end LinearCycles
end
