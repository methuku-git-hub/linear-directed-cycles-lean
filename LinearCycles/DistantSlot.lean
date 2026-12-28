module

public import LinearCycles.RawVisit
public import LinearCycles.IndependentPrice

/-! The metric estimate for a visit before using the selection comparison. The argument works for every nonempty interval shorter than the stopping length. -/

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

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.to_raw (hm : m < R) (hf : ∀ x, 0 ≤ F x) :
    let D := model ht e p w
    D.keptAvg m (fun y => exp (-D.tax y) * F y) ≤ exp m * avg D.law m F := by
  let D := model ht e p w
  have hc := D.retention s.advance.1 s.plan.bounds.eps s.plan.bounds.small (s.ready s.valid).one hm
  have hn : exp (-(m:ℝ)) ≤ D.sigma m :=
    (exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (by linarith [s.plan.bounds.small] : 2*ε ≤ 1)))).trans hc
  have hp := (s.advance.1 _ hm).1
  apply (div_le_iff₀ hp).mpr
  have he : 0 ≤ avg D.law m F := avg_nonneg _ fun _ _ => hf _
  refine le_trans (b := avg D.law m F) ?_ ?_
  · apply avg_mono
    intro x _
    refine (mul_le_of_le_one_left (mul_nonneg (exp_pos _).le (hf x)) (weight_mem D.test_unit _).2).trans ?_
    exact mul_le_of_le_one_left (hf x) (exp_le_one_iff.mpr (neg_nonpos.mpr ((s.ready s.valid).tax _)))
  have hh := mul_le_mul_of_nonneg_left hn (mul_nonneg (exp_pos (m:ℝ)).le he)
  rw [exp_neg,mul_comm (exp _) _,mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',mul_one] at hh
  rw [mul_comm (avg _ _ _) (exp _)] at hh
  exact hh

theorem Selected.horizon_gt (hk : k < R) : k < p.horizon := by
  have := s.bound
  unfold Pieces.limit at this
  rw [s.plan.horizon]
  omega

theorem Selected.distant_finish (hk : k+1 < R) (a₀ : Fin (p.radius+3)) (g : Aut X) (v : V) :
    let D := model ht e p w
    D.keptAvg (k+1) (fun y => exp (-D.tax y) * finishHit ht e p a₀ g v y) ≤
      exp ((k+1:ℕ):ℝ) * (metricFactor p (k+1) * best (walkMetric ht e p w) (g • e) v) :=
  (s.to_raw hk (F := finishHit ht e p a₀ g v) (fun _ => (atVertex_unit _ _).1)).trans
    (mul_le_mul_of_nonneg_left (raw_finish ht e w a₀ g v (s.horizon_gt (by omega))) (exp_pos _).le)

theorem Selected.distant_start (hk : k+1 < R) (a₀ : Fin (p.radius+3)) (v u₀ : V) :
    backRead ht e w u₀ (k+1) (startHit ht e p a₀ v) ≤
      exp ((k+1:ℕ):ℝ) * (metricFactor p (k+1) * best (walkMetric ht e p w) v u₀) := by
  let D := model ht e p w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (raw_start ht e s.valid a₀ v u₀
    (s.horizon_gt (by omega : k < R))) (exp_pos _).le)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro b _
  have hh := s.to_raw hk (F := rawBack ht e w a₀ v u₀ b)
    (fun _ => mul_nonneg (atVertex_unit _ _).1 (atVertex_unit _ _).1)
  refine le_trans (le_of_eq ?_) hh
  refine D.kept_congr fun y _ => ?_
  unfold rightTest startHit rawBack atVertex
  split <;> simp_all

end LinearCycles.Pieces
end
