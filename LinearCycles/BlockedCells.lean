module

public import LinearCycles.ExitOptions

/-! For each forbidden partner and each role, at most ten billion possible cells need to be excluded. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Tour
open Finset Equiv DirectedCycles
open scoped Classical

variable {E : Type} [Fintype E] {V : Type}

variable {src : E → V} {m : E → Prop} {x y : E} {v : V}
namespace Wiring
variable (w : Wiring src m)
variable (dst : E → V) {p q : Cell E} {A : Finset (Cell E)}

theorem rejected_col {b : ℕ} (h : ∀ y, (col A y).card ≤ b) (x : E) :
    (col (cells src dst \ w.allowedCells dst A) x).card ≤ b * 10^10 := by
  let F := fun y => (col A y).image fun q => (q.1,x)
  rw [mul_comm]
  refine le_trans ?_ (Nat.mul_le_mul_right b (w.near_size x))
  refine price b (F := F) ?_ (fun y _ => card_image_le.trans (h y))
  intro p hp
  obtain ⟨h,hx⟩ := mem_filter.mp hp
  obtain ⟨q,hq,hh⟩ := w.rejected dst h
  obtain ⟨he,hn⟩ := w.mem_options.mp (w.options_symm hh)
  exact ⟨q.2,by rwa [← hx],mem_image.mpr
    ⟨q,mem_filter.mpr ⟨hq,rfl⟩,Prod.ext he hx.symm⟩⟩

def LossAtMost (src dst : E → V) (L : Finset (Cell E)) (a : ℝ) : Prop :=
  ∀ x, ((row (cells src dst \ L) x).card : ℝ) ≤ a ∧
    ((col (cells src dst \ L) x).card : ℝ) ≤ a

theorem discard_bound {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x, ((row A x).card : ℝ) ≤ d/10^14 ∧ ((col A x).card : ℝ) ≤ d/10^14) :
    LossAtMost src dst (w.allowedCells dst A) (d/1000) := by
  let b := ⌊d/10^14⌋₊
  have hu : ((b*10^10 : ℕ) : ℝ) ≤ d/1000 := by
    have hb : (b:ℝ) ≤ d/10^14 := Nat.floor_le (by positivity)
    push_cast
    linarith
  intro x
  exact ⟨(Nat.cast_le.mpr ((w.rejected_row dst x).trans
    (Nat.mul_le_mul_right _ (Nat.le_floor (h x).1)))).trans hu,
    (Nat.cast_le.mpr (w.rejected_col dst (fun y => Nat.le_floor (h y).2) x)).trans hu⟩

end Wiring

end LinearCycles.Tour
end
