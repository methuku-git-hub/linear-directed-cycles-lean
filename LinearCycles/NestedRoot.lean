module

public import LinearCycles.JoinScale

/-! Quantitative conversion of nested discrete cutoffs to a fixed positive exponent in the original terminal length. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Real Filter Topology
variable {α ε : ℝ} {C R t B : ℕ}
variable {H L b d z m : ℕ} {p : Plan}

def spliceDegree (b C B : ℕ) := (2*(C+3)) * (2*(20*b)) * (2*B)
def spliceExponent (b C B : ℕ) : ℝ := (spliceDegree b C B : ℝ)⁻¹

theorem degree_pos (C : ℕ) (hb : 0 < b) (hB : 0 < B) : 0 < spliceDegree b C B := by
  unfold spliceDegree
  positivity

theorem exponent_bounds (C : ℕ) (hb : 0 < b) (hB : 0 < B) :
    0 < spliceExponent b C B ∧ spliceExponent b C B ≤ 1 := by
  have hh : 1 ≤ (spliceDegree b C B : ℝ) := by exact_mod_cast degree_pos C hb hB
  exact ⟨inv_pos_of_pos (by linarith),inv_le_one_of_one_le₀ hh⟩

theorem root_linear (hB : 0 < B) : cutRoot B R ≤ R :=
  le_trans (Nat.le_self_pow hB.ne' _) (root_le hB)

theorem root_inverse (hB : 0 < B) (ht : 2 ≤ cutRoot B R) :
    R < (cutRoot B R)^(2*B) := by
  rw [pow_mul]
  exact (root_upper hB).trans_le (Nat.pow_le_pow_left (by nlinarith) B)

theorem nested_le (C : ℕ) (hb : 0 < b) :
    shortWindow b C t ≤ seamFloor b t ∧ seamFloor b t ≤ t :=
  ⟨root_linear (by omega),floor_le hb⟩

theorem nested_upper (hb : 0 < b) (hB : 0 < B) (ht : t = cutRoot B R)
    (hz : 2 ≤ shortWindow b C t) : R < (shortWindow b C t)^(spliceDegree b C B) := by
  have hd := hz.trans (nested_le C hb).1
  have hh := hd.trans (nested_le C hb).2
  have hu : t < (seamFloor b t)^(2*(20*b)) := root_inverse (by omega) hd
  have hv : seamFloor b t < (shortWindow b C t)^(2*(C+3)) := root_inverse (by omega) hz
  unfold spliceDegree
  rw [pow_mul,pow_mul _ (2*(C+3))]
  subst t
  exact (root_inverse hB hh).trans_le
    (Nat.pow_le_pow_left (hu.le.trans (Nat.pow_le_pow_left hv.le _)) _)

theorem nested_power (hb : 0 < b) (hB : 0 < B) (ht : t = cutRoot B R)
    (hz : 2 ≤ shortWindow b C t) :
    (R:ℝ)^spliceExponent b C B ≤ shortWindow b C t := by
  have hh : (R:ℝ) ≤ (shortWindow b C t:ℝ)^(spliceDegree b C B) := by
    exact_mod_cast (nested_upper hb hB ht hz).le
  have hp : 0 < (spliceDegree b C B:ℝ) := by exact_mod_cast degree_pos C hb hB
  refine (rpow_le_rpow (by positivity) hh (exponent_bounds C hb hB).1.le).trans_eq ?_
  rw [← rpow_natCast_mul (by positivity),spliceExponent,mul_inv_cancel₀ hp.ne',rpow_one]

theorem nested_large (C : ℕ) (hb : 0 < b) (hB : 0 < B) (N : ℕ) :
    ∀ᶠ R in atTop, N ≤ shortWindow b C (cutRoot B R) := by
  filter_upwards [root_large hB ((N^(C+3))^(20*b))] with R h
  exact le_root (by omega) (le_root (by omega) h)

end LinearCycles.Pieces
end
