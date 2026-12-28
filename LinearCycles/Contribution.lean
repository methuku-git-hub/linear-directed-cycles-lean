module

public import LinearCycles.Rounded

/-! Recovering a weighted score from one recorded minority draw. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Record
open Finset Real Law
open scoped Classical

variable {V : Type} [Fintype V]

def useAt (B h : ℝ) := 0 < B ∧ h ≤ 12*B

def weight (B h : ℝ) := if useAt B h then h/B else 0

def signal (B h : ℝ) (f r : V → ℝ) (j : V) :=
  if useAt B h then r j/f j else 0

theorem paid (B h : ℝ) : B * weight B h = if useAt B h then h else 0 := by
  unfold weight
  split
  next he => exact mul_div_cancel₀ _ he.1.ne'
  rw [mul_zero]

namespace Minority
variable (m : Minority V) (h z : ℝ) (r : V → ℝ)

structure Local : Prop where
  pos : 0 ≤ h
  atom : ∀ j, 0 ≤ r j ∧ r j ≤ m.f j
  total : ∑ j ∈ m.G, r j ≤ h
  close : |(∑ j ∈ m.G, r j) - opposite m.d z * h| ≤ h/200

variable {m h z r}

theorem Local.ratio (e : m.Local h z r) (j : V) :
    0 ≤ r j / m.f j ∧ r j / m.f j ≤ 1 := by
  by_cases h : m.f j = 0
  · simp [h]
  exact ⟨div_nonneg (e.atom j).1 (m.nonneg j),
    (div_le_iff₀ (lt_of_le_of_ne (m.nonneg j) (Ne.symm h))).mpr (by simpa using (e.atom j).2)⟩

theorem Local.product (e : m.Local h z r) (j : V) : m.f j * (r j / m.f j) = r j := by
  by_cases hx : m.f j = 0
  · have hr := (e.atom j).2.trans_eq hx
    rw [hx,zero_mul,le_antisymm hr (e.atom j).1]
  exact mul_div_cancel₀ _ hx

theorem Local.contribution (e : m.Local h z r) {F : ℕ} (hF : 0 < F)
    (enabled : Prop) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    let B := m.mass F enabled
    Contribution (m.slot F hF enabled ht ht') (weight B h) (signal B h m.f r) z := by
  intro B
  let s := m.slot F hF enabled ht ht'
  have hi : (∑ j, s.g j * signal B h m.f r j) =
      if useAt B h then ∑ j ∈ m.G, r j else 0 := by
    by_cases hu : useAt B h
    · rw [ite_eq_left hu]
      conv_rhs => rw [← univ_inter m.G,← filter_mem_eq_inter,sum_filter]
      apply sum_congr rfl
      intro j _
      change (if 0 < B ∧ j ∈ m.G then m.f j else 0) * _ = _
      simp only [hu.1,true_and,signal,ite_eq_left hu,ite_mul,zero_mul,e.product]
    simp [signal,hu]
  have he : s.B * weight B h = if useAt B h then h else 0 := paid B h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold weight
    split
    next h₀ => exact div_nonneg e.pos h₀.1.le
    exact le_rfl
  · unfold weight
    split
    next h₀ => exact (div_le_iff₀ h₀.1).mpr h₀.2
    norm_num
  · intro j
    unfold signal
    split
    · exact (e.ratio j).1
    exact le_rfl
  · intro j
    unfold signal
    split
    · exact (e.ratio j).2
    norm_num
  · rw [hi,he]
    split
    · exact e.total
    exact le_rfl
  · rw [hi,he]
    split
    · exact e.close
    simp

theorem Local.mixed (e : m.Local h z r) (hz : 1/10 ≤ z ∧ z ≤ 9/10) :
    19/200*h ≤ m.b := by
  have he : 1/10 ≤ opposite m.d z := by unfold opposite; split <;> linarith
  have hp : ∑ j ∈ m.G, r j ≤ m.b := sum_le_sum fun j _ => (e.atom j).2
  linarith [(abs_le.mp e.close).1,mul_le_mul_of_nonneg_right he e.pos]

end Minority
end LinearCycles.Record
end
