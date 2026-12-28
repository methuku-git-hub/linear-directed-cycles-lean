module

public import LinearCycles.Code

/-! The mass lost at small grid levels is at most twelve, uniformly in
the number of centers and in the cut. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Record
open Finset Real Law
open scoped Classical

variable {V : Type} [Fintype V]
variable {D : Decoder V} {m : V → Minority V} {P : Finset V} {E : V → Prop}
  {z : V → ℝ} {I : V → Finset V} {H : ℝ}

structure Input (D : Decoder V) (m : V → Minority V) (z : V → ℝ) (H : ℝ)
    (I : V → Finset V) (P : Finset V) (E : V → Prop) : Prop where
  agree : ∀ a, D.f a = (m a).f
  site : ∀ v a, (m a).Local (D.h v a) (z v) (D.r v a)
  inside : ∀ v a, a ∉ I v → D.h v a = 0 ∧ ∀ j, D.r v a j = 0
  total : ∀ v, ∑ a, D.h v a = H
  unit : ∀ v, 0 ≤ z v ∧ z v ≤ 1
  mixed : ∀ v ∈ P, 1/10 ≤ z v ∧ z v ≤ 9/10
  enabled : ∀ v ∈ P, ∀ a ∈ I v, E a

namespace Input

variable (h : Input D m z H I P E) (F : ℕ)
include h

theorem outside (v a : V) (ha : a ∉ I v) :
    coeff D m F E v a = 0 ∧ ∀ j, vector D m F E v a j = 0 := by
  obtain ⟨h₁,h₂⟩ := h.inside v a ha
  simp [coeff,vector,weight,signal,h₁,h₂]

theorem upper (v : V) :
    (∑ a, (m a).mass F (E a) * coeff D m F E v a) ≤ H := by
  rw [← h.total v]
  apply sum_le_sum
  intro a _
  rw [coeff,paid]
  split
  · exact le_rfl
  exact (h.site v a).pos

theorem each (hF : 0 < F) {v : V} (hv : v ∈ P) (a : V) (ha : a ∈ I v) :
    D.h v a ≤ (m a).mass F (E a) * coeff D m F E v a + 12/F := by
  have hpos : (0:ℝ) < F := by positivity
  have hm := (h.site v a).mixed (h.mixed v hv)
  rw [coeff,paid]
  split
  · exact le_add_of_nonneg_right (by positivity)
  next hu =>
    have hl : (m a).b < 1/(F:ℝ) := by
      by_contra! hb
      have hx := (m a).large F hF (h.enabled v hv a ha) hb
      exact hu ⟨(by positivity : (0:ℝ) < 1/F).trans_le (hb.trans hx),by
        linarith [(h.site v a).pos]⟩
    rw [show (12:ℝ) / F = 12*(1/F) by ring]
    linarith [(h.site v a).pos]

theorem lower (hF : 0 < F) (hH : 1200 ≤ H) (v : V) (hv : v ∈ P) (hI : (I v).card ≤ F) :
    99/100 * H ≤ ∑ a, (m a).mass F (E a) * coeff D m F E v a := by
  have he := sum_le_sum (h.each F hF hv)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  have hh : ((I v).card : ℝ) * (12/(F:ℝ)) ≤ 12 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hI) (by norm_num)
  have h₁ := sum_subset (subset_univ (I v)) (f := D.h v) (fun a _ ha => (h.inside v a ha).1)
  have h₂ := sum_subset (subset_univ (I v))
    (f := fun a => (m a).mass F (E a) * coeff D m F E v a)
    (fun a _ ha => by rw [(h.outside F v a ha).1,mul_zero])
  rw [h₁,h.total,h₂] at he
  linarith

end Input
end LinearCycles.Record
end
