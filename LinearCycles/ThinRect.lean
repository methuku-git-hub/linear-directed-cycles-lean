module

public import LinearCycles.CleanLines

/-! A small set of rows together with at most as many surviving columns forms a permissible deletion batch. This bounds the offers between them. -/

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
variable {w : Wiring src m₀} {A B T : Finset E}
variable (h : Clean (adjacent src dst) O (reason w O F K) K (2*tiny D) S)

theorem mixed_clique (hA : A ⊆ fiber src dst b v) (hB : B ⊆ fiber src dst (!b) v) :
    Clique (adjacent src dst) (A ∪ B) := by
  have hf : ∀ x ∈ A ∪ B, ∃ c, port src dst c x = v := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact ⟨b,mem_fiber.mp (hA hx)⟩
    exact ⟨!b,mem_fiber.mp (hB hx)⟩
  intro x hx y hy
  obtain ⟨c,hc⟩ := hf x hx
  obtain ⟨d,hd⟩ := hf y hy
  exact mem_adj.mpr ⟨c,d,hc.trans hd.symm⟩

include h in
theorem Clean.thin (hk : 0 ≤ K) (hA : A ⊆ fiber src dst b v)
    (hB : B ⊆ fiber src dst (!b) v) (ha : Disjoint S A) (hb : Disjoint S B)
    (hl : B.card ≤ A.card) (hs : (A.card:ℝ) ≤ tiny D) :
    ((rect O b A B).card:ℝ) ≤ K * A.card / 10 := by
  by_cases he : A.Nonempty
  · have hu : rect O b A B ⊆ fresh O S (A ∪ B) := by
      intro q hq
      obtain ⟨ho,hx,hy⟩ := mem_rect.mp hq
      exact new_cell ho (mem_union_left _ hx) (disjoint_left.mp ha.symm hx)
        (mem_union_right _ (mem_union_right _ hy))
    have ht : ((A ∪ B).card:ℝ) ≤ 2*A.card := by
      exact_mod_cast (card_union_le _ _).trans (show A.card + B.card ≤ 2*A.card by omega)
    have hh := h.2 _ (he.mono subset_union_left) (disjoint_union_right.mpr ⟨ha,hb⟩)
      (ht.trans (by gcongr)) (mixed_clique hA hB)
    have hm := mul_le_mul_of_nonneg_left ht hk
    have hc := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hu)
    linarith only [hm,hc,hh]
  simp [rect,not_nonempty_iff_eq_empty.mp he]

omit [Fintype E] in
theorem rect_sum (O : Finset (Cell E)) (b : Bool) (A B : Finset E) :
    ∑ x ∈ A, ((lineAt (rect O b A B) b x).card:ℝ) = ((rect O b A B).card:ℝ) := by
  rw [← Nat.cast_sum,end_sum,filter_true_of_mem (fun _ h => (mem_rect.mp h).2.1)]

end LinearCycles.Cascade
end
