module

public import LinearCycles.ClassSelection
public import LinearCycles.PowerSmoothing

/-! The logarithmic cost of a selected exterior is linear in the initial number of pieces exposed at either end. -/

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

theorem penalty_initial (hn : 1 ≤ n) : penalty (n,n) ≤ (n:ℝ) := by
  have hu : curved n ≤ (n:ℝ) := by
    unfold curved
    simpa using rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
      (by norm_num : (9:ℝ)/10 ≤ 1)
  change (curved n+curved n)/100 ≤ _
  linarith [curved_nn n]

theorem class_bound (hr : 1 ≤ R) (hs : omitted R * exp (penalty d) < classLimit R C n) :
    exp (penalty d) < 64 * ratioLimit R C * exp (4*(n:ℝ)+1+penalty (n,n)) := by
  have hp : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  unfold omitted at hs
  rw [one_div,inv_mul_lt_iff₀ (by positivity)] at hs
  refine hs.trans_le ?_
  unfold classLimit exteriorBudget ratioLimit
  rw [exp_add _ (penalty (n,n)),pow_add]
  have hh : 2*(R:ℝ)+2 ≤ 4*R := by linarith
  calc
    _ ≤ (R:ℝ)^10 * ((R * ((4*(R:ℝ))*exp (4*(n:ℝ)+1))) * exp (penalty (n,n)) * (16*(R:ℝ)^C)) := by
      gcongr
    _ = _ := by ring

theorem penalty_bound (hr : 1 ≤ R) (hn : 1 ≤ n) (hl : log (ratioLimit R C) ≤ n)
    (hs : omitted R * exp (penalty d) < classLimit R C n) :
    curved d.1 + curved d.2 ≤ 10000*(n:ℝ) := by
  have he := log_lt_log (exp_pos _) (class_bound hr hs)
  have hp : 0 < ratioLimit R C := by unfold ratioLimit; positivity
  rw [log_exp,log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by norm_num) hp.ne'] at he
  change (curved d.1 + curved d.2)/100 < _ at he
  have hu : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith [penalty_initial hn,log_le_sub_one_of_pos (by norm_num : 0 < (64:ℝ))]

end LinearCycles.Pieces
end
