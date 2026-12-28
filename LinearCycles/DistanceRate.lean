module

public import LinearCycles.ConditionalSlot

/-! Combine exponential decay for large metric distances with the estimate in the number of pieces. The real t may be any certified lower bound on the distance. -/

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
variable {E : Outside X p}
open Cuts Extraction
variable {c : Window} {A : Finset (CutWord X p R c)} {d : ℕ × ℕ}
variable {Z : Fin (c.left+1) × Outside X p} {o : CutWord X p R c}
variable {E' E'' : Outside X p} {d' : ℕ × ℕ} {a' : ℝ}
variable {F : List (Letters X p) → ℝ} {o' : CutWord X p R c}
variable {G : V → List (Letters X p) → ℝ} {v : V} {z₀ : Option p.sizes}
variable {a₀ : Fin (p.radius+3)} {v₀ : V}

def hitFactor (p : Plan) := 8*((p.radius+3:ℕ):ℝ)^2

def distanceRate (p : Plan) (k : ℕ) (t : ℝ) :=
  hitFactor p * exp (4 - (curved k + t^((9:ℝ)/10))/400)

theorem curved_le (hk : 1 ≤ k) : curved k ≤ (k:ℝ) := by
  unfold curved
  simpa using rpow_le_rpow_of_exponent_le (by exact_mod_cast hk : 1 ≤ (k:ℝ))
    (by norm_num : (9:ℝ)/10 ≤ 1)

theorem factor_large (p : Plan) : 8 ≤ hitFactor p := by
  have hp : (1:ℝ) ≤ ((p.radius+3:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ p.radius+3)
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hp)

theorem near_rate (p : Plan) (ht' : 0 ≤ t) (hs : t ≤ 14*((k:ℝ)+1)) :
    slotRate k ≤ distanceRate p k t := by
  have hh := rpow_le_rpow ht' hs (by norm_num : (0:ℝ) ≤ 9/10)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hh
  have ha : (14:ℝ)^((9:ℝ)/10) ≤ 14 := by
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 14) (by norm_num : (9:ℝ)/10 ≤ 1)
  have he := curved_sub k 1
  have hx : ((k:ℝ)+1)^((9:ℝ)/10) ≤ curved k + 1 := by
    simpa only [curved,Nat.cast_add,Nat.cast_one,Real.one_rpow] using he
  have hu := hh.trans (mul_le_mul ha hx (by positivity) (by norm_num))
  refine mul_le_mul (factor_large p) (exp_le_exp.mpr ?_) (exp_pos _).le
    (le_trans (by norm_num) (factor_large p))
  linarith [curved_nn k]

theorem far_rate (p : Plan) (hs : 14*((k:ℝ)+1) ≤ t) :
    hitFactor p * exp (7*((k:ℝ)+1)-t) ≤ distanceRate p k t := by
  have hp : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hh : t^((9:ℝ)/10) ≤ t := by
    simpa using rpow_le_rpow_of_exponent_le hp (by norm_num : (9:ℝ)/10 ≤ 1)
  have hv : curved k ≤ (k:ℝ)+1 := by
    rcases Nat.eq_zero_or_pos k with h|h
    · simp [h,curved,Real.zero_rpow (by norm_num : (9:ℝ)/10 ≠ 0)]
    linarith [curved_le h]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
    (le_trans (by norm_num) (factor_large p))

end LinearCycles.Pieces
end
