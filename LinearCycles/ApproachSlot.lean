module

public import LinearCycles.GapHit

/-! Read a slot from the nearer end. After paying for the extension and the marked piece, the exponent still contains minus one twentieth of the gap to the power 9/10. -/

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

def slotRate (k : ℕ) := 8 * exp (3 - curved k/20)

theorem Selected.slot_rate (s : Selected ht e p α ε H C u L b₀ w R) (hl : 2*k+1 ≤ l) :
    expansion p l (k+1) * (4 * exp (-p.score k)) ≤ slotRate k := by
  have hh := gap_gain s.plan.wide.upper (show k ≤ l-(k+1) by omega)
  rw [show l-(k+1)+k+1 = l by omega] at hh
  rw [expansion,slotRate,s.plan.score_eq,mul_mul_mul_comm,← exp_add,show (2:ℝ)*4=8 by norm_num]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

def visitTest (ht : VertexTransitive X) (e : V) (i : ℕ) (a₀ : Fin (p.radius+3))
    (v : V) (o : CutWord X p R c) := atVertex v (slotVisit ht e p i a₀.val (List.ofFn o.2))

omit [Fintype V] in
theorem from_left (ht : VertexTransitive X) (e : V) (hl : i+k < R)
    (a₀ : Fin (p.radius+3)) (v : V) (o : CutWord X p R c) :
    visitTest ht e (i+k) a₀ v o =
      finishHit ht e p a₀ (frame ht e ((List.ofFn o.2).take i)) v (addLeft i (k+1) o) := by
  rw [visitTest,visit_last _ _ (Nat.le_add_right i k) (by simpa using hl),
    finishHit,addLeft,readLeft,← Nat.add_assoc]

omit [Fintype V] in
theorem from_right (ht : VertexTransitive X) (e : V) (hl : j+k < R)
    (a₀ : Fin (p.radius+3)) (v : V) (o : CutWord X p R c) :
    visitTest ht e (R-(j+(k+1))) a₀ v o =
      startHit ht e p a₀ v (rightBase ht e j (k+1) o) (addRight ht e j (k+1) o) := by
  let l := List.ofFn o.2
  let u := R-(j+(k+1))
  let g := frame ht e (l.take u)
  have he : rightBase ht e j (k+1) o = g • e := by
    simp only [rightBase,cutExterior,exterior,outsideData,List.length_ofFn,cut_prefix _ (Nat.zero_le _)]
    rfl
  have hn : u ≤ R-j-1 := by unfold u; omega
  rw [visitTest,visit_first _ _ hn (by simp; omega),show R-j-1+1 = R-j by omega]
  rw [startHit,he,addRight,readRight,List.length_ofFn,readFrom,
    initial_turn _ _ _ _ (align_root ht e g),align,mul_smul,smul_inv_smul]

variable (s : Selected ht e p α ε H C u L b₀ w R)
variable (h : CoreClass ht e p R c w C n (i,j) A) (hl : i+j+(k+1) < R)
include s h hl

theorem CoreClass.bound_left (a₀ : Fin (p.radius+3)) (v : V) :
    classMean (cutLaw ht e p R c w) A (visitTest ht e (i+k) a₀ v) ≤
      expansion p (R-(i+j)) (k+1) * (4 * exp (-p.score k)) := by
  obtain ⟨o,ho⟩ := show A.Nonempty by
    by_contra! hh
    have hp := h.pos
    simp [hh,Extraction.mass] at hp
  let g := frame ht e ((List.ofFn o.2).take i)
  have hf : ∀ y, 0 ≤ finishHit ht e p a₀ g v y := fun _ => (atVertex_unit _ _).1
  refine le_trans (le_of_eq ?_) ((h.left_mean s (Nat.succ_pos k) hl hf).trans
    (mul_le_mul_of_nonneg_left (s.finish_hit (by omega : k+1 < R) a₀ g v) (expand_pos _ _ _).le))
  unfold classMean
  refine congrArg (· / _) (sum_congr rfl fun z hz => ?_)
  have he := congrArg (fun z => z.2.left) (h.same z hz o ho)
  change (List.ofFn z.2).take i = (List.ofFn o.2).take i at he
  rw [from_left ht e (by omega : i+k < R),he]

theorem CoreClass.bound_right (a₀ : Fin (p.radius+3)) (v : V) :
    classMean (cutLaw ht e p R c w) A (visitTest ht e (R-(j+(k+1))) a₀ v) ≤
      expansion p (R-(i+j)) (k+1) * (4 * exp (-p.score k)) := by
  obtain ⟨o,ho⟩ := show A.Nonempty by
    by_contra! hh
    have hp := h.pos
    simp [hh,Extraction.mass] at hp
  have hg : ∀ b y, 0 ≤ startHit ht e p a₀ v b y := fun _ _ => (atVertex_unit _ _).1
  rw [funext (from_right ht e (by omega : j+k < R) a₀ v (c := c))]
  exact (h.right_mean s (Nat.succ_pos k) hl ho hg (startHit_free _ _ _ _)).trans
    (mul_le_mul_of_nonneg_left (s.start_hit (by omega : k+1 < R) a₀ v _) (expand_pos _ _ _).le)

end LinearCycles.Pieces
end
