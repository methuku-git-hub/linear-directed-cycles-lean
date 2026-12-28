module

public import LinearCycles.Readable

/-! Sparse description of all mixed vertices in a region. Neither the
set P nor the cut determines the decoder. Only the labels are transmitted. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Record
open Finset Real Law
open scoped Classical

variable {V : Type} [Fintype V]

structure Describes (D : Decoder V) (z : V → ℝ) (P : Finset V) (L : ℝ)
    {F : ℕ} (C : Code V F) : Prop where
  covers : ∀ v ∈ P, marked D L C v
  accurate : ∀ v, marked D L C v → |score D C v - z v| ≤ 1/20

variable [DecidableEq V] {D : Decoder V} {m : V → Minority V} {P : Finset V} {E : V → Prop}
  {z : V → ℝ} {I : V → Finset V} {H : ℝ}

theorem sample_code (h : Input D m z H I P E) {F : ℕ} (hF : 0 < F)
    (hI : ∀ v, (I v).card ≤ F) (hH : 1200 ≤ H)
    (N M : V → Finset V)
    (hn : ∀ i j, j ≠ i → j ∉ N i → Disjoint (I i) (I j))
    (hm : ∀ a i, i ∉ M a → a ∉ I i)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (h₁ : tail (t*H) ≤ 1/4)
    (h₂ : ∀ i, (N i).card * tail (t*H) ≤ 1/4)
    (h₃ : ∀ a, (M a).card * tail (t*H) ≤ 1/4) :
    ∃ C : Code V F, Describes D z P (t*H) C ∧
      (∀ a ∈ sites C, E a) ∧ (∀ a l d j, C a = some (l,d,some j) → 0 < D.f a j) ∧
      ((sites C).card : ℝ) ≤ 4*t*∑ a, if E a then (m a).b else 0 := by
  let S := fun a => (m a).slot F hF (E a) ht.le ht'
  have hv (v a : V) : Contribution (S a) (coeff D m F E v a) (vector D m F E v a) (z v) := by
    unfold vector
    rw [h.agree]
    exact (h.site v a).contribution hF (E a) ht.le ht'
  have hl (v : V) (hv' : v ∈ P) :
      99/100*(t*H) ≤ t*∑ a, (S a).B * coeff D m F E v a :=
    (show 99/100*(t*H) = t*(99/100*H) by ring).trans_le
      (mul_le_mul_of_nonneg_left (h.lower F hF hH v hv' (hI v)) ht.le)
  have hH' : 0 < H := by linarith
  obtain ⟨x,hx,hh,he,hc⟩ := marking S I N M hn hm (by positivity) h₁ h₂ h₃
    (coeff D m F E) (vector D m F E) z P h.unit (h.outside F) hv
    (fun v => mul_le_mul_of_nonneg_left (h.upper F v) ht.le) hl
  let C := encode m hF E x
  have hC (v) : marked D (t*H) C v ↔ hasMark (t*H) (coeff D m F E) x v := by
    unfold C marked hasMark
    rw [decode_X]
  refine ⟨C,⟨fun v h' => (hC v).mpr (hh v h'),?_⟩,?_,?_,?_⟩
  · intro v hv'
    unfold score C
    rw [decode_X,decode_Y]
    exact he v ((hC v).mp hv')
  · intro a ha
    have h' := (S a).supported (hx a) ((site_iff m hF E x a).mp ha)
    exact ((m a).active F hF h'.1).1
  · intro a l d j hj
    have hj' : x a = some (some j) := by
      simp only [C,encode,Option.map_eq_some_iff] at hj
      obtain ⟨y,hy,he'⟩ := hj
      exact hy.trans (congrArg (fun z => some z.2.2) he')
    have hf := ((S a).supported (hx a) (by simp [hj'])).2 j hj'
    rw [h.agree]
    simp only [S,Minority.slot] at hf
    split at hf
    · exact hf
    · exact (lt_irrefl _ hf).elim
  · unfold C
    rw [record_size]
    have hsum : ∑ a, (S a).B ≤ 2 * ∑ a, if E a then (m a).b else 0 := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro a _
      rw [mul_ite,mul_zero]
      exact ((m a).rounded F hF (E a)).2
    exact hc.trans ((mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*t)).trans_eq (by ring))

end LinearCycles.Record
end
