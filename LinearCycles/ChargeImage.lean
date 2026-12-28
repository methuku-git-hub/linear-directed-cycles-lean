module

public import LinearCycles.ChargeClass

/-! Sum a comparison over any list of coordinates determining the finer exterior within the selected class. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Extraction
open Finset Real
open scoped Classical

variable {Ω I E : Type} {p : Ω → ℝ} {U A D : Finset Ω}
variable {d : I → Ω → E} {r : I → E → ℝ} {w : I → ℝ} {L : Finset I}
variable {i j : I} {x : Ω} {e : E} {B C η : ℝ}

variable {T t : ℝ} {F : Ω → ℝ} {Y : Type} [DecidableEq Y]

theorem Good.compress (h : Good p d r w L T η i A) (hj : j ∈ L) (ht : 0 ≤ t)
    (hf : ∀ x ∈ A, 0 ≤ F x) (q : E → Y) (S : Finset Y) (G : Y → ℝ)
    (hn : ∀ y ∈ S, 0 ≤ G y) (hs : ∀ x ∈ A, q (d j x) ∈ S)
    (hi : ∀ x ∈ A, ∀ y ∈ A, q (d j x) = q (d j y) → d j x = d j y)
    (hb : ∀ x ∈ A, r j (d j x) * exp (w j - w i) * t * F x ≤ r i (d i x) * G (q (d j x)))
    (he : ∀ x ∈ A, ∀ y ∈ A, d j x = d j y → F x = F y) :
    (∑ x ∈ A, p x * F x) * t ≤ mass p A * ∑ y ∈ S, G y := by
  refine (h.charge hj ht hf (G := fun z => G (q z)) hb he).trans
    (mul_le_mul_of_nonneg_left ?_ h.pos.le)
  have hinj : Set.InjOn q (↑(A.image (d j)) : Set E) := by
    intro z hz z' hz' hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz'
    exact hi x hx y hy hq
  rw [← sum_image hinj]
  apply sum_le_sum_of_subset_of_nonneg _ (fun y hy _ => hn y hy)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact hs x hx

end LinearCycles.Extraction
end
