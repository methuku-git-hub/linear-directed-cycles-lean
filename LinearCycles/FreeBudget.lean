module

public import LinearCycles.FreeRate
public import LinearCycles.NeighborhoodMoment

/-! The encounter estimate on both free sides uses no exterior score. Waiting longer than the short initial regime makes the endpoint bound applicable at every charged gap. -/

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
variable {K : ℕ} {I : Type} {U₀ : Finset I} {z₁ : I → V}
variable {ω : ℝ} {v' : V}

abbrev freePay (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ) :=
  readPay ht e w (fun _ : List (Letters X p) => 1)

abbrev FreeBudget (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (dir : Bool) (N D : ℕ) (f : V → ℝ) (J : ℕ → ℝ) :=
  VisitBudget ht e w (fun _ : List (Letters X p) => 1) dir N D ((p.radius+3:ℕ):ℝ) f
    (fun _ => 1) J

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.free_point (hl : shortEnd u < k) (hk : k+1 < R) (dir : Bool)
    (a₀ : Fin (p.radius+3)) (hd : best (walkMetric ht e p w) v₀ v ≤ exp (-(i:ℝ))) :
    2 * freePay ht e p w dir (k+1) v₀ (edgePoint ht e p dir a₀ v) ≤
      pointCost p.radius * decay (freeRate α) (k+1) * decay (freeRate α) i := by
  cases dir
  · rw [walk_symm] at hd
    simp only [freePay,readPay,Bool.false_eq_true,ite_false,reversePay,forwardPay,one_mul]
    refine free_price p s.plan.wide.alpha s.plan.wide.upper hd (s.free_start hl hk a₀ v v₀) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (raw_start ht e s.valid a₀ v v₀ (s.horizon_gt (by omega : k < R))) (exp_pos _).le)
    rw [Finset.mul_sum]
    exact sum_le_sum fun b _ => s.free_raw hk (F := rawBack ht e w a₀ v v₀ b)
      (fun _ => mul_nonneg (atVertex_unit _ _).1 (atVertex_unit _ _).1)
  let g := shift ht e v₀
  have hg : best (walkMetric ht e p w) (g • e) v ≤ exp (-(i:ℝ)) := by
    rw [show g • e = v₀ from shift_eq _ _ _]; exact hd
  simp only [freePay,readPay,ite_true,forwardPay,one_mul]
  exact free_price p s.plan.wide.alpha s.plan.wide.upper hg (s.free_finish hl hk a₀ g v)
    ((s.free_raw hk (F := finishHit ht e p a₀ g v) (fun _ => (atVertex_unit _ _).1)).trans
      (mul_le_mul_of_nonneg_left (raw_finish ht e w a₀ g v (s.horizon_gt (by omega))) (exp_pos _).le))

theorem Selected.free_budget (dir : Bool) (hn : N < R)
    (hv : LinearVisits (walkMetric ht e p w) U₀ z₁ B) (hb : 0 ≤ B)
    (hk : SufficientWait p.radius (freeRate α) B K) (hl : shortEnd u+2 ≤ K) (b : ℕ) :
    FreeBudget ht e p w dir N (waitLength K b)
      (insideSet (neighborhood (walkMetric ht e p w) U₀ z₁ b))
      (gapCost p.radius (freeRate α) (2*B*exp (2*b))) := by
  have hp := freeRate_pos s.plan.wide.alpha
  have hd := hl.trans (wait_large K b)
  have hs := walk_neighbors ht e p w hv hb b
  refine ⟨unit_charge ht e p,insideSet_nn _,readHits_cap ht e _ dir,
    by exact_mod_cast (by omega : 1 ≤ p.radius+3),by omega,fun _ => zero_le_one,rfl,
    gapCost_nn _ hp (by positivity),wait_budget hp hb hk b N,?_⟩
  intro i j hj hu
  obtain _|k := j
  · omega
  refine ⟨gapCost p.radius (freeRate α) (2*B*exp (2*b)) (k+1) / 2,fun v => ?_,by ring_nf; exact le_rfl⟩
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  exact edge_sum hs (walk_light ht e p w) hp (by positivity) fun a _ _ _ h =>
    s.free_point (by omega : shortEnd u < k) (by omega) dir a h

end LinearCycles.Pieces
end
