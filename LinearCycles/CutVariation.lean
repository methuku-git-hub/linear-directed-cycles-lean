module

public import LinearCycles.CutWeights

/-! Deterministic lower bound on total cut weight, control of its
total variation, and telescoping score increments over a block. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Cuts
open Finset Real
open scoped Classical

variable {U F : ℕ → ℝ} {L i j : ℕ} {d R c : ℝ}

def mass (U : ℕ → ℝ) (L : ℕ) (d : ℝ) := ∑ i ∈ range (L+1), weight U L d i
def movement (a : ℕ → ℝ) (L : ℕ) := ∑ i ∈ range L, |a (i+1) - a i|
def Mild (U : ℕ → ℝ) (L : ℕ) (R : ℝ) := ∀ i < L, U (i+1)-U i ≤ R

theorem mass_pos (U : ℕ → ℝ) (L : ℕ) (d : ℝ) : 0 < mass U L d :=
  sum_pos (fun _ _ => weight_pos _ _ _ _) (nonempty_range_iff.mpr (by omega))

theorem mass_more (U : ℕ → ℝ) (L : ℕ) (d : ℝ) :
    (∑ i ∈ range L, weight U L d i) ≤ mass U L d := by
  rw [mass,sum_range_succ]
  exact le_add_of_nonneg_right (weight_pos _ _ _ _).le

theorem mass_lb (h : Mild U L R) (hR : 0 ≤ R) (d : ℝ) :
    U L - U 0 ≤ R * mass U L d := by
  have hh := sum_le_sum (s := range L) fun i hi =>
    jump_paid (mem_range.mp hi) (h i (mem_range.mp hi)) hR d
  rw [sum_range_sub,← Finset.mul_sum,suffix_last] at hh
  exact (sub_le_sub_left (suffix_le U L 0) _).trans
    (hh.trans (mul_le_mul_of_nonneg_left (mass_more _ _ _) hR))

theorem movement_bound (h : Mild U L R) (hR : 0 ≤ R) (hd : 0 < d) :
    d * movement (weight U L d) L ≤ d + 2*R*mass U L d := by
  let a := weight U L d
  have hx (i) (hi : i ∈ range L) :
      d * |a (i+1)-a i| ≤ d*(a (i+1)-a i) + 2*R*a i := by
    have hi' := mem_range.mp hi
    have hs := weight_shift (U := U) (Nat.le_succ i) hi' hd
    have hn : 0 ≤ a i := (weight_pos _ _ _ _).le
    change a i * _ ≤ d*(a (i+1)-a i) at hs
    rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd,abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (h i hi') hn]
    linarith [mul_nonneg hR hn]
  have he := sum_le_sum hx
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,sum_range_sub] at he
  have hs : (∑ i ∈ range L, a i) ≤ mass U L d := mass_more U L d
  have hm : a L - a 0 ≤ 1 := sub_le_self _ (weight_pos U L d 0).le |>.trans (weight_le _ _ _ hd)
  exact he.trans (add_le_add ((mul_le_mul_of_nonneg_left hm hd.le).trans_eq (mul_one _))
    (mul_le_mul_of_nonneg_left hs (by positivity)))

theorem tilt_shift (F : ℕ → ℝ) (c : ℝ) (hd : 0 < d) (i j : ℕ) (h : i+j ≤ L) :
    let w := weight (tilt F c) L d
    w i * (F i-F (i+j)) ≤ d * (w (i+j)-w i) + (c*j)*w i := by
  have he := weight_shift (U := tilt F c) (Nat.le_add_right _ _) h hd
  dsimp only
  unfold tilt at *
  push_cast at he
  linarith

end LinearCycles.Cuts
end
