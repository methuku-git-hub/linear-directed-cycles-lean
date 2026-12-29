module

public import LinearCycles.CascadeLimits

/-! Avoidance of the three events suffices for a stable deletion respecting every list and leaving at least four fifths of the target degree in every occupied fiber. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

open Tour
variable [Fintype E] {V : Type} {src dst : E → V} {m₀ : E → Prop}
  {O F : Finset (Cell E)} {S H : Finset E} {v : V} {b : Bool} {K D cap : ℝ}
  {q : Cell E}
variable (w : Wiring src m₀)
variable {L : Type} {J : L → Finset E} {t : L → ℝ}

theorem clean_exists (h : Degree src dst m₀ D) (hc : Covers src dst J t D)
    (hk : 0 < K) (hd : 1 ≤ 2*tiny D) (hs : O ⊆ cells src dst)
    (ha : ∀ l W, Witness src dst J t D l W → ¬alarm m₀ O F K W) :
    ∃ S, Under J t S ∧ Clean (adjacent src dst) O (reason w O F K) K (2*tiny D) S := by
  apply (reason_local w hs F K).clean (adj_refl src dst) hk.le hd hc.pos
  rintro ⟨l,W,hr,ht,hu,hp⟩
  have hw := hc.local_size h.pos.le hu
  exact ha l W ⟨hr,ht,hw⟩ (alarm_of_paid w hk hp (w.loss (h.small hw)))

theorem clean_size (h : Degree src dst m₀ D) (hc : Covers src dst J t D)
    (hs : Under J t S) : LocalSize src dst D S :=
  hc.local_size h.pos.le (fun l => (hs l).trans_le (le_add_of_nonneg_right
    (by have := h.pos; unfold tiny; positivity)))

theorem many_retained (h : Degree src dst m₀ D) (ht : LocalSize src dst D S)
    (he : (fiber src dst b v).Nonempty) :
    8/10*D ≤ ((((fiber src dst b v).filter m₀) \ S).card:ℝ) := by
  let A := (fiber src dst b v).filter m₀
  have hu : A ⊆ (A \ S) ∪ (S ∩ fiber src dst b v) := by
    intro x hx
    by_cases hs : x ∈ S
    · exact mem_union_right _ (mem_inter.mpr ⟨hs,(mem_filter.mp hx).1⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hs⟩)
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hu).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  have ha : 9/10*D ≤ (A.card:ℝ) := h.lower b v he
  change _ ≤ ((A \ S).card:ℝ)
  linarith only [ha,hh,ht b v,h.pos]

end LinearCycles.Cascade
end
