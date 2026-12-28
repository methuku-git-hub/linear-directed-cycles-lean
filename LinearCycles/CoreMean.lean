module

public import LinearCycles.ClassLinear

/-! Compare each expected charge on a selected class to the corresponding weighted mean on an isolated word. -/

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

abbrev CoreVisitBudget (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (dir : Bool) (l N D : ℕ) (M : ℝ) (f : V → ℝ) (J : ℕ → ℝ) :=
  VisitBudget ht e w (taxWeight (p := p) ht e w) dir N D M f (coreScale p l) J

def boundaryVertex (ht : VertexTransitive X) (e : V) (i j : ℕ) (dir : Bool)
    (o : CutWord X p R c) :=
  if dir then frame ht e ((List.ofFn o.2).take i) • e
  else (cutExterior ht e p R c (i,j) o).2.base

theorem right_pay_eq (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (m : ℕ) (v : V) (P : WordTest X p) :
    backRead ht e w v m (fun a => P (shift ht e a)) =
    reversePay ht e w (taxWeight ht e w) m v P := by
  refine sum_congr rfl fun a _ => ?_
  apply kept_congr
  intro x _
  simp only [rightTest,taxWeight,endsAt,atVertex]
  split <;> simp

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A)
    (hb : CoreVisitBudget ht e p w dir (R-(i+j)) N D M f J)
    (ho : o ∈ A) (hl : i+j+N < R)
include s h hb ho hl

theorem CoreClass.mean_charge (hm : m ≤ N) :
    classMean (cutLaw ht e p R c w) A (coreCharge ht e i j M D f dir m) ≤
      2 * paidHit ht e w (taxWeight (p := p) ht e w) dir D M f (coreScale p (R-(i+j)))
        (boundaryVertex ht e i j dir o) m := by
  rcases Nat.eq_zero_or_pos m with hm'|hm'
  · subst m
    have he : coreCharge ht e i j M D f dir 0 (R := R) (c := c) (p := p) = fun _ => 3 := by
      funext z
      simp [coreCharge]
    rw [he,class_const h.pos,hb.zero]
    norm_num
  have hr : i+j+m < R := by omega
  rw [paidHit,← mul_assoc,show 2 * coreScale p (R-(i+j)) m = expansion p (R-(i+j)) m from rfl]
  cases dir
  · let H := hitCharge ht e p M D f false m
    have hg (a : V) (x) : 0 ≤ H (shift ht e a) x := hitCharge_nn ht e hb.nn _ _ _ _ _ _ _
    have hf (a : V) : FreeTag (H (shift ht e a)) := charge_free _ _ _ _ _ _ _ _ _
    have hh := h.right_mean s hm' hr ho hg hf
    dsimp only at hh
    rw [right_pay_eq ht e p w m _ H] at hh
    refine le_trans (le_of_eq (class_congr ?_)) hh
    intro z _
    exact core_right_read ht e M D f hr.le z
  let g := frame ht e ((List.ofFn o.2).take i)
  let H := hitCharge ht e p M D f true m
  have hg (x) : 0 ≤ H g x := hitCharge_nn ht e hb.nn _ _ _ _ _ _ _
  have hh := h.left_mean s hm' hr hg
  refine le_trans (le_of_eq (class_congr ?_)) (hh.trans_eq ?_)
  · intro z hz
    have he := congrArg (fun z => z.2.left) (h.same z hz o ho)
    change (List.ofFn z.2).take i = (List.ofFn o.2).take i at he
    rw [core_left_read ht e M D f hr.le,he]
  exact congrArg (expansion p (R-(i+j)) m * ·)
    (aligned_cost w hb.factor (charge_covariant ht e p M D f true m) m g)

end LinearCycles.Pieces
end
