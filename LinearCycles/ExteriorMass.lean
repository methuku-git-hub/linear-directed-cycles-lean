module

public import LinearCycles.Law

/-! Finite classes chosen by maximizing the ratio of remaining mass to a reference weight with a penalty for exposing more data. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Extraction
open Finset Real
open scoped Classical

variable {Ω I E : Type} {p : Ω → ℝ} {U A D : Finset Ω}
variable {d : I → Ω → E} {r : I → E → ℝ} {w : I → ℝ} {L : Finset I}
variable {i j : I} {x : Ω} {e : E} {B C η : ℝ}

def mass (p : Ω → ℝ) (A : Finset Ω) := ∑ x ∈ A, p x

def fiber (A : Finset Ω) (d : I → Ω → E) (i : I) (e : E) :=
  A.filter fun x => d i x = e

def density (p : Ω → ℝ) (A : Finset Ω) (d : I → Ω → E) (r : I → E → ℝ)
    (w : I → ℝ) (i : I) (e : E) :=
  mass p (fiber A d i e) / (r i e * exp (w i))

theorem mass_mono (hp : ∀ x ∈ U, 0 < p x) (ha : A ⊆ D) (hd : D ⊆ U) :
    mass p A ≤ mass p D :=
  sum_le_sum_of_subset_of_nonneg ha (fun x hx _ => (hp x (hd hx)).le)

theorem mass_fibers (p : Ω → ℝ) (A : Finset Ω) (d : I → Ω → E) (i : I) :
    ∑ e ∈ A.image (d i), mass p (fiber A d i e) = mass p A := by
  exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem (d i) hx) _

theorem fiber_pos (hp : ∀ x ∈ U, 0 < p x) (ha : A ⊆ U) (he : e ∈ A.image (d i)) :
    0 < mass p (fiber A d i e) := by
  obtain ⟨a,ha',rfl⟩ := mem_image.mp he
  exact sum_pos (fun x hx => hp x (ha (mem_filter.mp hx).1)) ⟨a,mem_filter.mpr ⟨ha',rfl⟩⟩

structure Scheme (p : Ω → ℝ) (U : Finset Ω) (d : I → Ω → E) (r : I → E → ℝ)
    (L : Finset I) (i : I) (B C : ℝ) : Prop where
  pos : ∀ x ∈ U, 0 < p x
  start : i ∈ L
  budget : 0 < B
  cost : 0 < C
  upper : ∀ j ∈ L, ∀ e ∈ U.image (d j), mass p (fiber U d j e) ≤ C * r j e
  initial : ∑ e ∈ U.image (d i), r i e ≤ B

variable (h : Scheme p U d r L i B C)
include h

theorem Scheme.rate (hj : j ∈ L) (he : e ∈ U.image (d j)) : 0 < r j e :=
  pos_of_mul_pos_right ((fiber_pos h.pos Subset.rfl he).trans_le (h.upper j hj _ he)) h.cost.le

theorem Scheme.bound (ha : A ⊆ U) (hj : j ∈ L) (he : e ∈ A.image (d j)) :
    mass p (fiber A d j e) ≤ C * r j e :=
  (mass_mono h.pos (filter_subset_filter _ ha) (filter_subset _ _)).trans
    (h.upper j hj _ (image_mono _ ha he))

theorem Scheme.sum (ha : A ⊆ U) : ∑ e ∈ A.image (d i), r i e ≤ B :=
  (sum_le_sum_of_subset_of_nonneg (image_mono _ ha) fun _ he _ => (h.rate h.start he).le).trans h.initial

end LinearCycles.Extraction
end
