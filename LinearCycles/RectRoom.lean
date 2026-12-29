module

public import LinearCycles.BoardRoom

/-! All but the stated loss per line are potential partners. Sum over the first side of an arbitrary rectangle. -/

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

include g in
theorem Board.available (hx : x ∈ A) (b : Bool) (B : Finset E) :
    ((B ∩ fiber src dst (!b) (port src dst b x)).card:ℝ) ≤
      (lineAt (rect L b A B) b x).card + D/1000 := by
  let P := lineAt (rect L b A B) b x
  let Y := lineAt (cells src dst \ L) b x
  have hu : (B ∩ fiber src dst (!b) (port src dst b x)).card ≤ (P ∪ Y).card := by
    refine card_le_card_of_injOn (slot b x) ?_ ?_
    · intro y hy
      obtain ⟨hb,hf⟩ := mem_inter.mp hy
      obtain ⟨h₁,h₂⟩ := slot_at b x y
      by_cases h : slot b x y ∈ L
      · exact mem_union_left _ (mem_line.mpr
          ⟨mem_rect.mpr ⟨h,h₁.symm ▸ hx,h₂.symm ▸ hb⟩,h₁⟩)
      exact mem_union_right _ (mem_line.mpr
        ⟨mem_sdiff.mpr ⟨slot_mem (mem_fiber.mp hf),h⟩,h₁⟩)
    intro i _ j _ he
    exact (slot_at b x i).2.symm.trans ((congrArg (endAt (!b)) he).trans (slot_at b x j).2)
  have hh := Nat.cast_le (α := ℝ) |>.mpr (hu.trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  exact hh.trans (add_le_add le_rfl (g.loss_line b x))

include g in
theorem Board.rect_upper (b : Bool) (A B : Finset E) :
    ((rect L b A B).card:ℝ) ≤ (22/10*D)*A.card := rect_bound fun x _ => g.line b x

include g in
theorem Board.rect_lower {a : ℝ}
    (hh : ∀ x ∈ A, a + D/1000 ≤ ((B ∩ fiber src dst (!b) (port src dst b x)).card:ℝ)) :
    a*A.card ≤ ((rect L b A B).card:ℝ) := by
  have he : ∀ x ∈ A, a ≤ ((lineAt (rect L b A B) b x).card:ℝ) :=
    fun x hx => le_of_add_le_add_right ((hh x hx).trans (g.available hx b B))
  have hu := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,mul_comm,rect_sum] at hu
  exact hu

end LinearCycles.Cascade
end
