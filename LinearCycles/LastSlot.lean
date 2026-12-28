module

public import LinearCycles.TagAtoms

/-! The endpoint of the last piece can be replaced by any equivariant
slot of that piece. Keep the original interval factors unchanged. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Intervals.Model
open DirectedCycles Finset
open scoped Classical
open Restriction
variable {A V : Type} [Fintype A] [Fintype V]
variable (D : Model A V) {n k : ℕ}

open Kernel
variable {X : Digraph V} {e : V} {Y : List A → V}

structure LastSlot (D : Model A V) (X : Digraph V) (e : V) (Y : List A → V) : Prop where
  move : ∀ x : List A, ∃ g : automorphismGroup X, g • e = D.last x ∧
    ∀ y : List A, 0 < y.length → Y (x++y) = g • Y y
  fixed : ∀ g : automorphismGroup X, g • e = e → ∃ s, Preserves D g.val s ∧
    ∀ y : List A, 0 < y.length → Y (turn s y) = g • Y y

def slotRow (ht : VertexTransitive X) (e : V) (Y : List A → V) (n : ℕ) : Kernel V :=
  fun a b => avg D.law n (atEnd Y (weight D.test) ((shift ht e a)⁻¹ • b))

variable {D} (hy : D.LastSlot X e Y) (ht : VertexTransitive X) (hn : 0 < n)
include hy hn

omit [Fintype V] in
theorem LastSlot.move_row (ht : VertexTransitive X) (g : automorphismGroup X) (v : V) :
    D.slotRow ht e Y n (g • e) (g • v) = avg D.law n (atEnd Y (weight D.test) v) := by
  let h := (shift ht e (g • e))⁻¹ * g
  have hh : h • e = e := by
    unfold h
    rw [mul_smul,inv_smul_eq_iff,shift_eq]
  obtain ⟨s,hs,he⟩ := hy.fixed h hh
  rw [slotRow,← mul_smul,← turn_avg s D.law hs.raw]
  apply avg_congr
  intro x hx
  have hw : h • Y x = h • v ↔ Y x = v := h.val.injective.eq_iff
  rw [atEnd,atEnd,he x (by omega),turn_weight s hs.test,hw]

omit [Fintype V] in
theorem LastSlot.inv (ht : VertexTransitive X) :
    Sym X (D.slotRow ht e Y n) := by
  intro g a b
  let h : automorphismGroup X := ⟨g.toEquiv,g.map_arc⟩
  let u := shift ht e a
  let v := u⁻¹ • b
  have ha : u • e = a := shift_eq _ _ _
  have hb : u • v = b := smul_inv_smul _ _
  change D.slotRow ht e Y n (h • a) (h • b) = _
  conv_lhs => rw [← ha,← hb,← mul_smul,← mul_smul,hy.move_row hn]
  rw [← ha,← hb,hy.move_row hn]

theorem LastSlot.col (ht : VertexTransitive X) (v : V) :
    ∑ a, D.slotRow ht e Y n a v = D.sigma n := by
  change Kernel.col (D.slotRow ht e Y n) v = _
  rw [← (hy.inv hn ht).balance ht e v]
  have hu (w) : D.slotRow ht e Y n e w = avg D.law n (atEnd Y (weight D.test) w) := by
    simpa using hy.move_row hn ht 1 w
  simp only [row,hu]
  rw [← avg_sum]
  exact avg_congr _ fun x _ => by simp [atEnd]

end LinearCycles.Intervals.Model
end
