module

public import LinearCycles.Marking

/-! Rounding minority masses on a uniform finite grid. At a fixed scale
the intensity t is small enough for at most one draw per location. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Record
open Finset Real Law
open scoped Classical

variable {V : Type} [Fintype V]

def level (F : ℕ) (b : ℝ) := ⌈b*F⌉₊
def value (F : ℕ) (l : ℕ) : ℝ := l / (F : ℝ)

theorem round_up {F : ℕ} (hF : 0 < F) {b : ℝ} (hb : 1/(F:ℝ) ≤ b) (hb' : b ≤ 1) :
    b ≤ value F (level F b) ∧ value F (level F b) ≤ 2*b ∧ level F b ≤ F := by
  have h : (0:ℝ) < F := by positivity
  have hh := (div_le_iff₀ h).mp hb
  have hp : 0 ≤ b := (by positivity : (0:ℝ) ≤ 1/F).trans hb
  unfold value level
  rw [le_div_iff₀ h,div_le_iff₀ h]
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (mul_nonneg hp h.le)],
    Nat.ceil_le.mpr (mul_le_of_le_one_left h.le hb')⟩

structure Minority (V : Type) [Fintype V] where
  f : V → ℝ
  G : Finset V
  d : Prop
  nonneg : ∀ j, 0 ≤ f j
  small : (∑ j ∈ G, f j) ≤ 1

namespace Minority
variable (m : Minority V) (F : ℕ)

def b := ∑ j ∈ m.G, m.f j

theorem pos : 0 ≤ m.b := sum_nonneg fun j _ => m.nonneg j

def index (enabled : Prop) :=
  if enabled ∧ 1/(F:ℝ) ≤ m.b then level F m.b else 0

def mass (enabled : Prop) := value F (m.index F enabled)

theorem rounded (hF : 0 < F) (enabled : Prop) :
    m.index F enabled ≤ F ∧ m.mass F enabled ≤ (if enabled then 2*m.b else 0) := by
  unfold mass index
  split
  next h =>
    rw [ite_eq_left h.1]
    have he := round_up hF h.2 m.small
    exact ⟨he.2.2,he.2.1⟩
  split <;> simp [value,m.pos]

theorem large (hF : 0 < F) {enabled : Prop} (he : enabled) (hb : 1/(F:ℝ) ≤ m.b) :
    m.b ≤ m.mass F enabled := by
  unfold mass index
  rw [ite_eq_left ⟨he,hb⟩]
  exact (round_up hF hb m.small).1

theorem active (hF : 0 < F) {enabled : Prop} (hb : 0 < m.mass F enabled) :
    enabled ∧ m.b ≤ m.mass F enabled := by
  by_cases h : enabled ∧ 1/(F:ℝ) ≤ m.b
  · exact ⟨h.1,m.large F hF h.1 h.2⟩
  unfold mass index at hb
  rw [ite_eq_right h] at hb
  simp [value] at hb

def slot (hF : 0 < F) (enabled : Prop) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    Slot V t where
  B := m.mass F enabled
  g j := if 0 < m.mass F enabled ∧ j ∈ m.G then m.f j else 0
  bit := m.d
  rate := ht
  nonneg j := by split <;> simp [m.nonneg]
  total := by
    by_cases h : 0 < m.mass F enabled
    · simpa [h,← sum_filter,b] using (m.active F hF h).2
    simp only [h,false_and,ite_false,sum_const_zero]
    unfold mass value; positivity
  cap := by
    have he := (m.rounded F hF enabled).2
    split at he
    · nlinarith [show m.b ≤ 1 from m.small]
    nlinarith

end Minority
end LinearCycles.Record
end
