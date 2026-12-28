module

public import LinearCycles.DistanceRate
public import LinearCycles.NumericCharge
public import LinearCycles.DelayedSum

/-! Uniformly bounded sums of the stretched exponential and its first moment. A sixth-degree estimate on the exponential reduces the tail to the inverse squares. -/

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
open Encounters
variable {N D : ℕ} {M c₀ : ℝ} {dir : Bool}
variable {f : V → ℝ} {τ : List (Letters X p) → ℝ}
variable {P Q U : Aut X → List (Letters X p) → ℝ}
variable {β J : ℕ → ℝ}
variable {δ B σ : ℝ} {S : Finset V} {W : Kernel V}

def decay (δ : ℝ) (i : ℕ) := exp (-(δ * curved i))
def decayCost (δ : ℝ) := 1440 / δ^6

theorem decay_pos (δ : ℝ) (i : ℕ) : 0 < decay δ i := exp_pos _
theorem decay_le (h : 0 ≤ δ) (i : ℕ) : decay δ i ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h (curved_nn _)))

theorem sqrt_curved (hi : 1 ≤ i) : √(i:ℝ) ≤ curved i := by
  rw [sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hi) (by norm_num)

theorem decay_square (hd : 0 < δ) (hi : 1 ≤ i) :
    ((i:ℝ)+1)*decay δ i ≤ decayCost δ * (1/(i:ℝ)^2) := by
  have hn : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hp : 0 < (i:ℝ) := by linarith
  have hh := pow_div_factorial_le_exp (δ*√(i:ℝ)) (by positivity) 6
  rw [mul_pow,show 6 = 2*3 from rfl,pow_mul (√(i:ℝ)),sq_sqrt hp.le] at hh
  norm_num [Nat.factorial] at hh
  have he : decay δ i ≤ 720/(δ^6*(i:ℝ)^3) := by
    rw [decay,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
    linarith [hh.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_curved hi) hd.le))]
  refine le_trans (mul_le_mul (by linarith : (i:ℝ)+1 ≤ 2*i) he (decay_pos _ _).le (by positivity)) ?_
  unfold decayCost
  exact le_of_eq (by field_simp; ring)

theorem decay_sum (hd : 0 < δ) (N : ℕ) :
    ∑ i ∈ Finset.range N, ((i:ℝ)+1)*decay δ i ≤ 3 + decayCost δ := by
  let f := fun i : ℕ => ((i:ℝ)+1)*decay δ i
  have hf (i : ℕ) : 0 ≤ f i := mul_nonneg (by positivity) (decay_pos _ _).le
  have hu : ∑ i ∈ Finset.range 2, f i ≤ 3 := by
    norm_num [Finset.sum_range_succ,f]
    linarith [decay_le hd.le 0,decay_le hd.le 1]
  have hs : ∑ i ∈ Icc 2 N, f i ≤ decayCost δ := by
    have hh := square_tail (Icc 2 N) (by decide : 1 ≤ 1) fun i hi => (mem_Icc.mp hi).1
    refine (sum_le_sum fun i hi => decay_square hd ((le_of_lt (by decide : 1 < 2)).trans
      ((mem_Icc.mp hi).1))).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by unfold decayCost; positivity) (by simpa using hh)
  have hh : Disjoint (Finset.range 2) (Icc 2 N) := by
    exact disjoint_left.mpr fun _ hi hj => not_le.mpr (mem_range.mp hi) (mem_Icc.mp hj).1
  refine le_trans ?_ (add_le_add hu hs)
  rw [← sum_union hh]
  exact sum_le_sum_of_subset_of_nonneg (by
    intro i hi
    have := mem_range.mp hi
    simp only [mem_union,mem_range,mem_Icc]
    omega) (fun _ _ _ => hf _)

end LinearCycles.Pieces
end
