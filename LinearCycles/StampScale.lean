module

public import LinearCycles.TurnPayment

/-! Choose the common scale after fixing the piece radius. Allow a full tail and both exposed ends, plus all reserved sites and the inflated middle charges. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
open Filter
variable {N : ℕ}

def shortCap (N : ℕ) := (N:ℝ)^((1:ℝ)/1000)

structure StampScale (r N : ℕ) : Prop where
  one : 1 ≤ (N:ℝ)
  parts : 2*shortCap N*(r+4)+2 + (N:ℝ)^((201:ℝ)/20000) + (N:ℝ)^((1:ℝ)/10000) ≤ partCap N
  marks : 18*partCap N ≤ markCap N

theorem stamp_scale (r : ℕ) : ∀ᶠ N in atTop, StampScale r N := by
  filter_upwards [eventually_ge_atTop 1,
    scale_compare (2*((r:ℝ)+4)+4) (by norm_num : (201:ℝ)/20000 < 11/1000),
    scale_compare 18 (by norm_num : (11:ℝ)/1000 < 12/1000)] with N hn hp hm
  have h : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  refine ⟨h,le_trans ?_ hp,hm⟩
  have h₁ := rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/1000 ≤ 201/20000)
  have h₂ := rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/10000 ≤ 201/20000)
  have h₃ := one_le_rpow h (by norm_num : (0:ℝ) ≤ 201/20000)
  unfold shortCap
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (r:ℝ)+4)]

theorem StampScale.turn (a : StampScale r N) : 18*partCap N ≤ turnCap N :=
  a.marks.trans (rpow_le_rpow_of_exponent_le a.one (by norm_num))

theorem StampScale.positive (a : StampScale r N) : 1 ≤ shortCap N :=
  one_le_rpow a.one (by norm_num)

theorem tail_width (h : StampScale r s.size) : (s.tailSize:ℝ) ≤ 2*shortCap s.size := by
  have hb := s.exponent
  have hh : 1 ≤ cutRoot B s.size := le_root (by omega) (by
    rw [one_pow]
    exact_mod_cast h.one)
  have hr : ((cutRoot B s.size:ℝ)^100)^1000 ≤ (s.size:ℝ) := by
    rw [← pow_mul]
    exact_mod_cast (pow_le_pow_right₀ hh (by omega : 100*1000 ≤ B)).trans (root_le (by omega))
  have hu := rpow_le_rpow (by positivity) hr (by norm_num : (0:ℝ) ≤ 1/1000)
  rw [← rpow_natCast_mul (by positivity),show (↑(1000:ℕ):ℝ)*(1/1000) = 1 by norm_num,rpow_one] at hu
  unfold tailSize tailLength
  push_cast
  have hf : (cutRoot B s.size:ℝ)^100 ≤ shortCap s.size := hu
  linarith only [h.positive,hf]

end Selection

end LinearCycles.Pieces
end
