module

public import LinearCycles.RootedParts

/-! Count rooted sets by testing candidates. A negative answer removes one candidate. A positive answer also adds at most the degree many new candidates. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cascade
open DirectedCycles Finset Real
open scoped Classical

variable {E : Type} {N : E → Finset E} {C U W : Finset E} {x y : E} {d k m : ℕ}

theorem rooted_choose (hd : ∀ x, (N x).card ≤ d) (m : ℕ)
    (C : Finset E) (k : ℕ) (D : Finset (Finset E))
    (hc : C.card + d*k ≤ m) (h : ∀ W ∈ D, W.card = k ∧ Rooted N C W) :
    D.card ≤ m.choose k := by
  induction m generalizing C k D with
  | zero =>
    cases k with
    | zero =>
      rw [Nat.choose_zero_right]
      exact card_le_one.mpr fun U hu W hw =>
        (card_eq_zero.mp (h U hu).1).trans (card_eq_zero.mp (h W hw).1).symm
    | succ k =>
      by_cases he : D.Nonempty
      · obtain ⟨W,hw⟩ := he
        have hp := ((h W hw).2.start (card_pos.mp (by rw [(h W hw).1]; omega))).card_pos
        omega
      simp [not_nonempty_iff_eq_empty.mp he]
  | succ m ih =>
    cases k with
    | zero =>
      rw [Nat.choose_zero_right]
      exact card_le_one.mpr fun U hu W hw =>
        (card_eq_zero.mp (h U hu).1).trans (card_eq_zero.mp (h W hw).1).symm
    | succ k =>
      by_cases he : D.Nonempty
      case neg => simp [not_nonempty_iff_eq_empty.mp he]
      obtain ⟨W,hw⟩ := he
      obtain ⟨x,hx⟩ := (h W hw).2.start (card_pos.mp (by rw [(h W hw).1]; omega))
      let P := D.filter (fun W => x ∈ W)
      let B := D.filter (fun W => x ∉ W)
      have hp : P.card ≤ m.choose k := by
        have hi : Set.InjOn (fun W : Finset E => W.erase x) P := by
          intro U hu Z hz hf
          exact (insert_erase (mem_filter.mp hu).2).symm.trans
            ((congrArg (insert x) hf).trans (insert_erase (mem_filter.mp hz).2))
        rw [← card_image_of_injOn hi]
        refine ih (C.erase x ∪ N x) k _ ?_ ?_
        · have h₁ := card_union_le (C.erase x) (N x)
          have h₂ := hd x
          have h₃ := card_erase_of_mem hx
          have h₄ := card_pos.mpr (show C.Nonempty from ⟨x,hx⟩)
          rw [Nat.mul_succ] at hc
          omega
        intro Z hz
        obtain ⟨U,hu,rfl⟩ := mem_image.mp hz
        obtain ⟨hu,he⟩ := mem_filter.mp hu
        exact ⟨by rw [card_erase_of_mem he,(h U hu).1]; omega, (h U hu).2.hit he⟩
      have hb : B.card ≤ m.choose (k+1) := by
        refine ih (C.erase x) _ _ ?_ ?_
        · have := card_pos.mpr (show C.Nonempty from ⟨x,hx⟩)
          rw [card_erase_of_mem hx]; omega
        intro U hu
        obtain ⟨hu,he⟩ := mem_filter.mp hu
        exact ⟨(h U hu).1,(h U hu).2.miss he⟩
      rw [Nat.choose_succ_succ,← card_filter_add_card_filter_not (s := D) (fun W => x ∈ W)]
      exact Nat.add_le_add hp hb

end LinearCycles.Cascade
end
