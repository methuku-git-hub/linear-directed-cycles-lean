module

public import LinearCycles.ExteriorMass

/-! The largest penalized density has bounded exposure cost. Its conditional mass on any other recorded class is bounded by the relative reference weight and the change in penalty. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Extraction
open Finset Real
open scoped Classical

variable {Ω I E : Type} {p : Ω → ℝ} {U A D : Finset Ω}
variable {d : I → Ω → E} {r : I → E → ℝ} {w : I → ℝ} {L : Finset I}
variable {i j : I} {x : Ω} {e : E} {B C η : ℝ}

structure Peak (p : Ω → ℝ) (A : Finset Ω) (d : I → Ω → E) (r : I → E → ℝ)
    (w : I → ℝ) (L : Finset I) (j : I) (e : E) : Prop where
  index : j ∈ L
  occurs : e ∈ A.image (d j)
  best : ∀ k ∈ L, ∀ f ∈ A.image (d k),
    density p A d r w k f ≤ density p A d r w j e

theorem peak_exists (p : Ω → ℝ) (d : I → Ω → E) (r : I → E → ℝ)
    (w : I → ℝ) (hi : i ∈ L) (ha : A.Nonempty) :
    ∃ j e, Peak p A d r w L j e := by
  obtain ⟨⟨j,x⟩,hh,hm⟩ := exists_max_image (L ×ˢ A)
    (fun z => density p A d r w z.1 (d z.1 z.2))
    ((show L.Nonempty from ⟨i,hi⟩).product ha)
  obtain ⟨hj,hx⟩ := mem_product.mp hh
  refine ⟨j,d j x,hj,mem_image_of_mem _ hx,?_⟩
  intro k hk f hf
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
  exact hm (k,y) (mem_product.mpr ⟨hk,hy⟩)

variable (m : Peak p A d r w L j e) (h : Scheme p U d r L i B C) (ha : A ⊆ U)
include m h ha

theorem Peak.lower :
    mass p A ≤ B*exp (w i)*density p A d r w j e := by
  have hr := h.rate m.index (image_mono _ ha m.occurs)
  have hc := div_pos (fiber_pos h.pos ha m.occurs) (mul_pos hr (exp_pos (w j)))
  rw [← mass_fibers p A d i]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h.sum ha) (exp_pos _).le) hc.le)
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun f hf => ?_
  rw [mul_comm (_ * exp _) (density _ _ _ _ _ _ _)]
  exact (div_le_iff₀ (mul_pos (h.rate h.start (image_mono _ ha hf)) (exp_pos _))).mp
    (m.best _ h.start _ hf)

theorem Peak.short (hs : η < mass p A) :
    η*exp (w j) < B*exp (w i)*C := by
  have hr := h.rate m.index (image_mono _ ha m.occurs)
  have hh : density p A d r w j e * exp (w j) ≤ C := by
    unfold density
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hr (exp_pos _)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.bound ha m.index m.occurs) (exp_pos _).le
  have hb := h.budget
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (hs.trans_le (m.lower h ha)) (exp_pos _)) ?_
  rw [mul_assoc (B*exp _)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem Peak.compare {k : I} (hk : k ∈ L) {f : E} (hf : f ∈ A.image (d k)) :
    mass p (fiber (fiber A d j e) d k f) * r j e ≤
      mass p (fiber A d j e) * r k f * exp (w k - w j) := by
  have hr := h.rate m.index (image_mono _ ha m.occurs)
  have hc := h.rate hk (image_mono _ ha hf)
  have hm := m.best k hk f hf
  unfold density at hm
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,← mul_assoc] at hm
  have hu : mass p (fiber (fiber A d j e) d k f) ≤ mass p (fiber A d k f) :=
    mass_mono h.pos (filter_subset_filter _ (filter_subset _ _)) ((filter_subset _ _).trans ha)
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hr.le) (exp_pos _).le).trans hm

end LinearCycles.Extraction
end
