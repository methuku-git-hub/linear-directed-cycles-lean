module

public import LinearCycles.BlockedBids
public import LinearCycles.ShortageTail
public import LinearCycles.InternalTail

/-! The witness event is defined before any allocation. Avoidance excludes all three alarms for any subsequent feasible allocation. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour Law Sampling Allocation
variable {L M : Finset (Cell E)} {r K D Q : ℝ} (hr : 1 ≤ r)
  {b : Bool} {m₀ : E → Prop} {A B : Finset E}
  {z : ↥L → Bool} {q : Cell E}
variable [Fintype E] {V : Type} {src dst : E → V} {v : V}
variable (g : Board src dst m₀ L D)
variable (he : r⁻¹ * D = K) (a : Slack K Q k)
variable (C : Rules ↥L (fun _ : ↥L => Bool))
  (hread : C.reads id) (hcost : ∀ i, C.expected (bids L hr) i ≤ r⁻¹/10^6)

def witnessFail (m₀ : E → Prop) (K : ℝ) (k : ℕ) (W : Finset E) (z : ↥L → Bool) :=
  shortages L m₀ K W false z ∨ shortages L m₀ K W true z ∨
  danger C (incident L W) (K*W.card/2000) k z ∨
  K*W.card/500 ≤ ((innerOffers (offers L z) W).card:ℝ)

omit [Fintype E] in
theorem fail_of_alarm {s : C.Id → ℝ} (hk : 0 < k) (hd : C.rank k)
    (hs : Feasible C.uses (fun i => C.fee i z) s)
    (hh : alarm m₀ (offers L z) (blocked C s) K W) : witnessFail C m₀ K k W z := by
  rcases hh with ⟨b,hb⟩|hb|hb
  · cases b
    · exact .inl hb
    exact .inr (.inl hb)
  · exact .inr (.inr (.inl (many_blocked C hk hd hs hb)))
  exact .inr (.inr (.inr hb))

include g a he hread hcost in
theorem Board.saturation_tail (hw : W.Nonempty) :
    (independent (bids L hr)).prob (danger C (incident L W) (K*W.card/2000) k) ≤
      exp (-(4*Q*W.card)) := by
  refine danger_tail C _ hread hcost a (by exact_mod_cast card_pos.mpr hw) ?_
  rw [incident,indices_size (show touching L W ⊆ L from filter_subset _ _)]
  have hh := mul_le_mul_of_nonneg_left (g.touch_count W)
    (inv_nonneg.mpr (by linarith : 0 ≤ r))
  rw [← he]
  linarith only [hh]

end LinearCycles.Cascade
end
