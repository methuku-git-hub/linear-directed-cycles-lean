module

public import LinearCycles.DiffuseCenters

/-! Any kernel with sufficiently small entries, stationary middle
exceptions and local volume gives a cycle at its own scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles
open DirectedCycles Kernel Real
open scoped Classical

variable {V : Type} [Fintype V] {X : Digraph V} {e : V} {u r : ℕ}

open Prune Finset Law
variable {K : Kernel V} {L τ ξ D B : ℝ} {M : Mask V}

theorem Diffuse.cycle (h : Diffuse X e r K D L ξ)
    (hc : Connected X) (ht : VertexTransitive X)
    (he : 0 ≤ ξ) (hξ : ξ ≤ 1/10^64) (hL : 10^130 ≤ L)
    (hD : (10*r : ℝ)^2 * L^10 ≤ D) :
    ∃ C : Cycle X, Tests.density r L * Nat.card V / 2 ≤ C.length := by
  let τ : ℝ := 1/10^15
  let B := (10*r : ℝ)^2 * L^5
  let p := Tests.density r L
  have hτ : 0 < τ := by unfold τ; norm_num
  have hτ' : τ ≤ 1/10^6 := by unfold τ; norm_num
  have hL' : 10^18 ≤ L := by linarith
  have hr := h.steps
  have ht' : 1 ≤ (10*r : ℝ) := by
    have h₀ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    linarith
  have hl : 1 ≤ L := by linarith
  have hl' : 0 < L := by linarith
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht') (one_le_pow₀ hl)
  have hbd : B ≤ D := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 5 ≤ 10))
    (by positivity : 0 ≤ (10*r : ℝ)^2)).trans hD
  have hbig : 2*10^9*L ≤ D/20 := by
    have hu := pow_le_pow_left₀ (by norm_num) hL' 4
    have hh : L^5 ≤ B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht')
    linarith [mul_le_mul_of_nonneg_right hu hl'.le]
  obtain ⟨hD',_,hp,hd,hw,hsmall⟩ := Tests.price_values hr hL'
  have hbud : 200*L*(B*(2*D⁻¹*(τ^4)⁻¹)) ≤ τ^4 := by
    refine le_trans ?_ (scale_budget h.scale hτ (zero_lt_one.trans_le ht') (by
      unfold τ
      linarith))
    unfold B
    have := h.positive
    gcongr
  obtain ⟨T,E,Z,hf,_,hn,hh⟩ := h.cover (M := fun _ _ _ => False) hc ht hτ hτ'
    (by unfold τ; linarith) hb hbd hbig hbud (by intro; simp)
    (by intro; simp [excludedMass,he])
  have hV : 0 < Nat.card V := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨e⟩
  exact hf.cycle hV hn hh (le_refl τ) hL' hp hd (fun v => h.ball_size ht v _ le_rfl)
    h.max_entry h.positive (hw.trans hD) hr hsmall

theorem Diffuse.bounded (h : Diffuse X e r K D L ξ)
    (hc : Connected X) (ht : VertexTransitive X)
    (he : 0 ≤ ξ) (hξ : ξ ≤ 1/10^64) (hL : 10^130 ≤ L)
    (hD : (10*r : ℝ)^2 * L^10 ≤ D)
    {m : ℕ} {U : ℝ} (hr : r ≤ m) (hU : L ≤ U) :
    ∃ C : Cycle X, (Tests.density m U/2) * Nat.card V ≤ C.length := by
  obtain ⟨C,hC⟩ := h.cycle hc ht he hξ hL hD
  have h₀ := h.steps
  have hl : 0 < L := by linarith
  have hp : Tests.density m U ≤ Tests.density r L := by
    unfold Tests.density
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  refine ⟨C,le_trans ?_ hC⟩
  rw [div_mul_eq_mul_div]
  gcongr

end LinearCycles
end
