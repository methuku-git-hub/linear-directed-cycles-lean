module

public import LinearCycles.DangerTail
public import LinearCycles.BoardTails

/-! Count every saturated cell. This also covers all saturated cells whose offers were activated. -/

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
variable (C : Rules ↥L (fun _ : ↥L => Bool)) {s : C.Id → ℝ}

def blocked (s : C.Id → ℝ) := (univ \ C.survivors s).image Subtype.val

theorem blocked_iff (i : ↥L) : i.val ∈ blocked C s ↔ i ∉ C.survivors s := by
  simp [blocked]

theorem allowed_iff (i : ↥L) :
    i.val ∈ offers L z \ blocked C s ↔ z i = true ∧ i ∈ C.survivors s := by
  rw [mem_sdiff,offer_mem,blocked_iff,not_not]
  exact and_congr_left fun _ => ⟨fun ⟨_,h⟩ => h,fun h => ⟨i.property,h⟩⟩

abbrev incident (L : Finset (Cell E)) (W : Finset E) := indices L (touching L W)

theorem incident_mem (i : ↥L) : i ∈ incident L W ↔ i.val.1 ∈ W ∨ i.val.2 ∈ W := by
  simp [incident,indices,mem_touching]

theorem blocked_count (W : Finset E) :
    (touching (blocked C s) W).card ≤ (incident L W \ C.survivors s).card := by
  have hu : touching (blocked C s) W ⊆ (incident L W \ C.survivors s).image Subtype.val := by
    intro q hq
    obtain ⟨hb,hh⟩ := mem_touching.mp hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨(incident_mem i).mpr hh,(mem_sdiff.mp hi).2⟩,rfl⟩
  exact (card_le_card hu).trans card_image_le

theorem many_blocked (hk : 0 < k) (hd : C.rank k)
    (hs : Feasible C.uses (fun i => C.fee i z) s)
    (hh : K * W.card / 2000 ≤ ((touching (blocked C s) W).card:ℝ)) :
    danger C (incident L W) (K*W.card/2000) k z :=
  dangerous C hk hd hs (hh.trans (Nat.cast_le.mpr (blocked_count C W)))

end LinearCycles.Cascade
end
