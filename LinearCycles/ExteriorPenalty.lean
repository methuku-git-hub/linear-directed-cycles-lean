module

public import LinearCycles.ScoreChange
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A one-step estimate for revealing a gap and the following marked piece. Leave at least as many pieces as the gap unexposed. The estimate then telescopes in either order. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction
variable {ht : VertexTransitive X} {p : Plan} {w : Edge X → ℝ}
variable {i j k l m n a b : ℕ} {x y z : List (Letters X p)}
variable {g : Aut X} {α ε t : ℝ} {u b₀ C H L R : ℕ}

def curved (n : ℕ) := (n:ℝ)^((9:ℝ)/10)

theorem curved_nn (n : ℕ) : 0 ≤ curved n := by unfold curved; positivity

theorem curved_sub (n m : ℕ) : curved (n+m) ≤ curved n + curved m := by
  unfold curved
  rw [Nat.cast_add]
  exact Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)

theorem curved_gain (h : m ≤ n) :
    curved (n+m) ≤ curved n + (9/10)*curved m := by
  by_cases hn : n = 0
  · have hm : m = 0 := by omega
    simp [curved,hn,hm,Real.zero_rpow (by norm_num : (9:ℝ)/10 ≠ 0)]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hu : (m:ℝ)/n ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast h)
  have hx : 0 ≤ (m:ℝ)/n := by positivity
  have ht := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ (m:ℝ)/n)
    (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)
  have hh : (m:ℝ)/n ≤ ((m:ℝ)/n)^((9:ℝ)/10) := by
    rcases hx.eq_or_lt with hz|hz
    · exact hz.symm.trans_le (Real.rpow_nonneg hx _)
    simpa using Real.rpow_le_rpow_of_exponent_ge hz hu (by norm_num : (9:ℝ)/10 ≤ 1)
  have he : (n:ℝ)*((m:ℝ)/n) = m := by field_simp
  have hf := mul_le_mul_of_nonneg_left (ht.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 9/10)) _)) (curved_nn n)
  unfold curved at *
  rw [← Real.mul_rpow hp.le (by positivity),mul_add,mul_one,mul_add,mul_one,
    mul_left_comm _ ((9:ℝ)/10),← Real.mul_rpow hp.le hx,he] at hf
  rwa [Nat.cast_add]

def outsidePenalty (i j : ℕ) := (curved i+curved j)/100

theorem outside_increase (i j k l : ℕ) :
    outsidePenalty (i+k) (j+l) - outsidePenalty i j ≤ (curved k+curved l)/100 := by
  unfold outsidePenalty
  linarith [curved_sub i k,curved_sub j l]

theorem gap_gain (ha : α ≤ 1) (hm : m ≤ n) :
    score α (n+m+1) - score α n + curved (m+1)/100 ≤
      score α m + 3 - curved m/20 := by
  have hh := score_sub α (n+m) 1
  have hx := curved_sub m 1
  have he := curved_gain hm
  have hu := curved_nn m
  unfold score curved at *
  simp only [Nat.cast_add,Nat.cast_one,Real.one_rpow] at *
  linarith

end LinearCycles.Pieces
end
