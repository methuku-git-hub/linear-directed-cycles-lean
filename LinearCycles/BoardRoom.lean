module

public import LinearCycles.BidDeviation
public import LinearCycles.AvailableRect

/-! The number of possible partners in either role is controlled by the opposite fiber. Every missing cell consumes one unit of the row or column allowance. -/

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

structure Board (src dst : E → V) (m₀ : E → Prop) (L : Finset (Cell E)) (D : ℝ) : Prop where
  degree : Degree src dst m₀ D
  opposite : ∀ b x, (fiber src dst (!b) (port src dst b x)).Nonempty
  valid : L ⊆ cells src dst
  loss : Wiring.LossAtMost src dst L (D/1000)

variable (g : Board src dst m₀ L D)

omit [Fintype E] in
theorem line_inj (L : Finset (Cell E)) (b : Bool) (x : E) :
    Set.InjOn (endAt (E := E) (!b)) ↑(lineAt L b x) := by
  intro q hq t ht he
  exact cell_ext b ((mem_line.mp hq).2.trans (mem_line.mp ht).2.symm) he

include g in
theorem Board.line (b : Bool) (x : E) : ((lineAt L b x).card:ℝ) ≤ 22/10*D := by
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn _ ?_ (line_inj L b x)))
    (g.degree.upper (!b) (port src dst b x))
  intro q hq
  obtain ⟨h,he⟩ := mem_line.mp hq
  exact mem_fiber.mpr ((same_port (g.valid h) b).trans (congrArg _ he))

include g in
theorem Board.in_rect (b : Bool) (x : E) (A B : Finset E) :
    (lineAt (rect L b A B) b x).card ≤
      (B ∩ fiber src dst (!b) (port src dst b x)).card := by
  refine card_le_card_of_injOn _ ?_ (line_inj _ _ _)
  intro q hq
  obtain ⟨h,he⟩ := mem_line.mp hq
  obtain ⟨ho,_,hb⟩ := mem_rect.mp h
  exact mem_inter.mpr ⟨hb,
    mem_fiber.mpr ((same_port (g.valid ho) b).trans (congrArg _ he))⟩

include g in
theorem Board.loss_line (b : Bool) (x : E) :
    ((lineAt (cells src dst \ L) b x).card:ℝ) ≤ D/1000 := by
  cases b
  · exact (g.loss x).1
  exact (g.loss x).2

def slot (b : Bool) (x y : E) : Cell E := if b then (y,x) else (x,y)

omit [Fintype E] in
theorem slot_at (b : Bool) (x y : E) :
    endAt b (slot b x y) = x ∧ endAt (!b) (slot b x y) = y := by cases b <;> exact ⟨rfl,rfl⟩

theorem slot_mem (he : port src dst (!b) y = port src dst b x) :
    slot b x y ∈ cells src dst := by
  cases b
  · exact mem_filter.mpr ⟨mem_univ _,he⟩
  exact mem_filter.mpr ⟨mem_univ _,he.symm⟩

end LinearCycles.Cascade
end
