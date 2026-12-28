module

public import LinearCycles.CoreMoment
public import LinearCycles.ShellSum

/-! The price of prescribing one slot at the far end of a paid extension, with the gap indexed by its full length. -/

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

def edgePoint (ht : VertexTransitive X) (e : V) (p : Plan) (dir : Bool)
    (a : Fin (p.radius+3)) (v : V) : WordTest X p :=
  fun g x => atVertex v (g • (if dir then finalAt ht e p.radius a.val x else initial e p.radius a.val x))

theorem walk_light (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ) :
    Light (walkMetric ht e p w) := metric_light _ _ _ _ _ _

theorem walk_symm (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ) (x y : V) :
    best (walkMetric ht e p w) x y = best (walkMetric ht e p w) y x :=
  best_symm (walk_light ht e p w) (edge_symmetric _ _) x y

theorem distance_price (p : Plan) (k i : ℕ) :
    distanceRate p k i ≤ hitFactor p * exp 5 * decay (1/400) (k+1) * decay (1/400) i := by
  have hp : 0 ≤ hitFactor p := by unfold hitFactor; positivity
  unfold distanceRate decay
  rw [mul_assoc (hitFactor p),mul_assoc (hitFactor p),← exp_add,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hp
  change 4 - (curved k + curved i)/400 ≤ _
  have he : curved 1 = 1 := by simp [curved]
  linarith [curved_sub k 1]

theorem Selected.core_point (s : Selected ht e p α ε H C u L b₀ w R)
    (hl : 2*k+1 ≤ l) (hk : k+1 < R) (dir : Bool) (a₀ : Fin (p.radius+3))
    (hb : best (walkMetric ht e p w) v₀ v ≤ exp (-(i:ℝ))) :
    expansion p l (k+1) * readPay ht e w (taxWeight ht e w) dir (k+1) v₀
      (edgePoint ht e p dir a₀ v) ≤ hitFactor p * exp 5 * decay (1/400) (k+1) * decay (1/400) i := by
  refine le_trans ?_ (distance_price p k i)
  cases dir
  · simp only [readPay,Bool.false_eq_true,ite_false,← right_pay_eq]
    rw [walk_symm] at hb
    exact s.joint_rate hl (Nat.cast_nonneg i) hb (s.start_hit hk a₀ v v₀) (s.distant_start hk a₀ v v₀)
  let g := shift ht e v₀
  have hg : best (walkMetric ht e p w) (g • e) v ≤ exp (-(i:ℝ)) := by
    rw [show g • e = v₀ from shift_eq _ _ _]
    exact hb
  exact s.joint_rate hl (Nat.cast_nonneg i) hg (s.finish_hit hk a₀ g v) (s.distant_finish hk a₀ g v)

end LinearCycles.Pieces
end
