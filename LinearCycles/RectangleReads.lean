module

public import LinearCycles.WitnessRangeBound

/-! All large-rectangle tests at a center use only offers made there. -/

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
open Region
variable [Fintype E] {V : Type} {X : Digraph V} {src dst : E → V}
  {u : ℕ} {i j : ↥L} {v : V} {y : ↥L → Bool}

theorem station_end (hl : L ⊆ cells src dst)
    (ha : endAt b i.val ∈ fiber src dst b v) : station dst i = v := by
  cases b
  · exact mem_fiber.mp ha
  exact (show src i.val.2 = dst i.val.1 from (mem_filter.mp (hl i.property)).2).symm.trans
    (mem_fiber.mp ha)

theorem rect_local (hl : L ⊆ cells src dst)
    (ha : Agree (region X u (station dst) {v}) y z) (hA : A ⊆ fiber src dst b v) :
    rect (offers L y) b A B = rect (offers L z) b A B := by
  ext q
  rw [mem_rect,mem_rect]
  refine and_congr_left fun hh => seen ha (fun hq => mem_filter.mpr ⟨mem_univ _,?_⟩)
  rw [station_end (i := ⟨q,hq⟩) hl (hA hh.1)]
  exact Region.Near.of_mem (mem_singleton_self _)

theorem fewer_local (hl : L ⊆ cells src dst)
    (ha : Agree (region X u (station dst) {v}) y z) :
    tooFew src dst L K D b v y ↔ tooFew src dst L K D b v z := by
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  have hh := mem_powerset.mp (mem_product.mp (mem_filter.mp ht).1).1
  unfold failsRect
  rw [rect_local hl ha hh]

end LinearCycles.Cascade
end
