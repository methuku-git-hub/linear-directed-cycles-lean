module

public import LinearCycles.SlotColumn

/-! Combine the row bound on a traversed gap with the column sum of a prescribed slot of the adjacent piece. Both reading directions give the same cost. -/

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

theorem tax_factors (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (x y : List (Letters X p)) :
    let D := model ht e p w
    exp (-D.tax (x++y)) ≤ exp (-D.tax x) * exp (-D.tax y) := by
  dsimp only
  rw [← exp_add,exp_le_exp,← neg_add,neg_le_neg_iff]
  exact tax_both (mark (p := p)) _ _

def finishHit (ht : VertexTransitive X) (e : V) (p : Plan) (a₀ : Fin (p.radius+3))
    (g : Aut X) (v : V) (x : List (Letters X p)) :=
  atVertex v (g • finalAt ht e p.radius a₀.val x)

def startHit (ht : VertexTransitive X) (e : V) (p : Plan) (a₀ : Fin (p.radius+3))
    (v b : V) (x : List (Letters X p)) :=
  atVertex v (shift ht e b • initial e p.radius a₀.val x)

omit [Fintype V] in
theorem startHit_free (ht : VertexTransitive X) (e : V) (a₀ : Fin (p.radius+3)) (v b : V) :
    FreeTag (startHit ht e p a₀ v b) := by
  intro x a t u
  rw [startHit,startHit,free_initial e _ _ x a t u]

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.tax_left (x y : List (Letters X p)) :
    let D := model ht e p w
    exp (-D.tax (x++y)) ≤ exp (-D.tax x) :=
  (tax_factors ht e w x y).trans (mul_le_of_le_one_right (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr ((s.ready s.valid).tax y))))

theorem Selected.tax_right (x y : List (Letters X p)) :
    let D := model ht e p w
    exp (-D.tax (x++y)) ≤ exp (-D.tax y) :=
  (tax_factors ht e w x y).trans (mul_le_of_le_one_left (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr ((s.ready s.valid).tax x))))

theorem Selected.finish_hit (hk : k+1 < R) (a₀ : Fin (p.radius+3)) (g : Aut X) (v : V) :
    let D := model ht e p w
    D.keptAvg (k+1) (fun y => exp (-D.tax y) * finishHit ht e p a₀ g v y) ≤
      4*exp (-p.score k) := by
  let D := model ht e p w
  have hh := s.gap_test (by omega : k < R) g (fun b => oneSlot ht e p w a₀ b v)
    (fun b => oneSlot_nn _ _ _ _ _ _ _)
  rw [s.slot_col,mul_one] at hh
  refine (D.kept_split s.advance.1 s.plan.bounds.small hk (F := fun y =>
    exp (-D.tax y) * finishHit ht e p a₀ g v y)
    (fun _ => mul_nonneg (exp_pos _).le (atVertex_unit _ _).1)).trans ?_
  rw [show 4*exp (-p.score k) = 2*(2*exp (-p.score k)) by ring]
  refine mul_le_mul_of_nonneg_left (le_trans (D.kept_mono ?_) hh) (by norm_num)
  intro x _
  have he := oneSlot_mean ht e p w a₀ (g * frame ht e x) v
  rw [mul_smul,← show endpoint ht e x = frame ht e x • e from rfl] at he
  rw [← he,← D.kept_scale]
  apply D.kept_mono
  intro y hy
  rw [finishHit,final_append _ _ _ _ _ (by omega),mul_smul]
  exact mul_le_mul_of_nonneg_right (s.tax_left x y) (atVertex_unit _ _).1

theorem Selected.start_hit_step (hk : k+1 < R) (a₀ : Fin (p.radius+3)) (b v u₀ : V) :
    let D := model ht e p w
    D.keptAvg (k+1) (rightTest ht e w u₀ (startHit ht e p a₀ v) b) ≤
      4*exp (-p.score k) * oneSlot ht e p w a₀ b v := by
  let D := model ht e p w
  let H := startHit ht e p a₀ v
  have hf : ∀ a y, 0 ≤ H a y := fun _ _ => (atVertex_unit _ _).1
  have he := oneSlot_first ht e p w a₀ (shift ht e b) v
  rw [shift_eq] at he
  rw [show k+1 = 1+k by omega]
  refine (D.kept_split s.advance.1 s.plan.bounds.small (by omega : 1+k < R)
    (F := rightTest ht e w u₀ H b) (rightTest_nonneg ht e w hf b)).trans ?_
  rw [show 4*exp (-p.score k) * oneSlot ht e p w a₀ b v =
    2*(2*exp (-p.score k) * oneSlot ht e p w a₀ b v) by ring,← he,← D.kept_scale 1 (2*exp (-p.score k))]
  refine mul_le_mul_of_nonneg_left (D.kept_mono ?_) (by norm_num)
  intro x hx
  have hh := s.gap_test (by omega : k < R) (shift ht e b * frame ht e x) (atVertex u₀)
    (fun _ => (atVertex_unit _ _).1)
  rw [atVertex_sum,mul_one] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (hf b x))
  rw [← D.kept_right]
  refine D.kept_mono fun y _ => ?_
  simp only [rightTest,H,startHit,initial_append _ _ _ (by omega : 0 < x.length),
    endpoint_append,mul_smul,atVertex]
  split
  · simp only [mul_one]
    exact mul_le_mul_of_nonneg_right (s.tax_right x y) (hf b x)
  simp

theorem Selected.start_hit (hk : k+1 < R) (a₀ : Fin (p.radius+3)) (v u₀ : V) :
    backRead ht e w u₀ (k+1) (startHit ht e p a₀ v) ≤ 4*exp (-p.score k) := by
  refine le_trans (sum_le_sum fun b _ => s.start_hit_step hk a₀ b v u₀) ?_
  rw [← Finset.mul_sum,s.slot_col,mul_one]

end LinearCycles.Pieces
end
