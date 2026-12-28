module

public import LinearCycles.ExteriorBlocks

/-! Group the weighted test by a finer exterior. A single pointwise bound against a nonnegative charge at each finer exterior suffices, even if some ambient atoms have zero mass. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Extraction
open Finset Real
open scoped Classical

variable {Ω I E : Type} {p : Ω → ℝ} {U A D : Finset Ω}
variable {d : I → Ω → E} {r : I → E → ℝ} {w : I → ℝ} {L : Finset I}
variable {i j : I} {x : Ω} {e : E} {B C η : ℝ}

variable {T t : ℝ} {F : Ω → ℝ} {G : E → ℝ}

theorem Good.charge (h : Good p d r w L T η i A) (hj : j ∈ L) (ht : 0 ≤ t) (hf : ∀ x ∈ A, 0 ≤ F x)
    (hb : ∀ x ∈ A, r j (d j x) * exp (w j - w i) * t * F x ≤ r i (d i x) * G (d j x))
    (he : ∀ x ∈ A, ∀ y ∈ A, d j x = d j y → F x = F y) :
    (∑ x ∈ A, p x * F x) * t ≤ mass p A * ∑ e ∈ A.image (d j), G e := by
  change mass (fun x => p x * F x) A * t ≤ _
  rw [← mass_fibers (fun x => p x * F x) A d j,Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  let D := fiber A d j (d j x)
  have hm : mass (fun y => p y * F y) D = mass p D * F x := by
    rw [mass,mass,Finset.sum_mul]
    apply sum_congr rfl
    intro y hy
    obtain ⟨ha,hb⟩ := mem_filter.mp hy
    rw [he y ha x hx hb]
  change mass _ D * _ ≤ _
  rw [hm]
  apply le_of_mul_le_mul_right _ (h.rate x hx)
  have hh := mul_le_mul_of_nonneg_right (h.compare j hj x hx) (mul_nonneg ht (hf x hx))
  have hu := mul_le_mul_of_nonneg_left (hb x hx) h.pos.le
  unfold D
  linarith only [hh,hu]

end LinearCycles.Extraction
end
