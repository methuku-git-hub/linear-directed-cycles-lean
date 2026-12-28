module

public import LinearCycles.LabelProduct
public import LinearCycles.FreeBudget

/-! A common cost for markers separated by D pieces in either direction, with both free and fixed exteriors. The cost decreases as the exponential of minus a positive constant times D to the power 9/10. -/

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
open Tests
variable {z₂ : V} {a₂ : Pair p.radius} {η : ℝ}
variable {Z₁ : Finset I} {pos : I → ℕ} {slotNo : I → Fin (p.radius+3)} {label : I → V}
variable {q₁ : ℝ} {a₃ : I}

def labelPrice (r : ℕ) (α : ℝ) (D : ℕ) := pointCost r * decay (freeRate α) D

theorem labelPrice_pos (r : ℕ) (α : ℝ) (D : ℕ) : 0 < labelPrice r α D :=
  mul_pos (pointCost_pos _) (decay_pos _ _)

theorem labelPrice_le (r : ℕ) (hd : D ≤ j) (ha : 0 < α) (hδ : freeRate α ≤ δ) :
    pointCost r * decay δ j * decay δ 0 ≤ labelPrice r α D := by
  have hp := freeRate_pos ha
  refine (mul_le_of_le_one_right (mul_nonneg (pointCost_pos _).le (decay_pos _ _).le)
    (decay_le (hp.le.trans hδ) 0)).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (mul_le_mul hδ
    (rpow_le_rpow (Nat.cast_nonneg D) (Nat.cast_le.mpr hd) (by norm_num : (0:ℝ) ≤ 9/10))
    (curved_nn D) (hp.le.trans hδ)))) (pointCost_pos _).le

theorem walk_zero (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ) (v z : V) :
    best (walkMetric ht e p w) v z ≤ exp (-(↑(0:ℕ):ℝ)) := by
  simpa using (walk_light ht e p w).one v z

variable (s : Selected ht e p α ε H C u L b₀ w R)
include s

theorem Selected.core_labels (dir : Bool) (hl : 2*N ≤ l+1) (hn : N < R) (hd : 1 ≤ D) :
    LabelBudget ht e w (taxWeight (p := p) ht e w) dir N D (coreScale p l)
      (labelPrice p.radius α D) := by
  refine ⟨tax_charge ht e p w,hd,fun _ => (exp_pos _).le,coreScale_zero p l,
    (labelPrice_pos _ _ _).le,?_⟩
  intro i j hj hu a z
  obtain _|k := j
  · omega
  have he := expand_pos p (l-i) (k+1)
  refine ⟨labelPrice p.radius α D / expansion p (l-i) (k+1),fun v => ?_,?_⟩
  · rw [le_div_iff₀' he]
    refine (s.core_point (by omega) (by omega) dir a (walk_zero ht e p w v z)).trans ?_
    exact labelPrice_le _ hj s.plan.wide.alpha (by unfold freeRate; linarith [s.plan.wide.upper])
  rw [← mul_div_assoc,div_le_iff₀ he]
  exact (mul_le_mul_of_nonneg_right (scale_split p l i _) (labelPrice_pos _ _ _).le).trans_eq
    (mul_right_comm _ _ _)

theorem Selected.free_labels (dir : Bool) (hn : N < R) (hd : shortEnd u+2 ≤ D) :
    LabelBudget ht e w (fun _ : List (Letters X p) => 1) dir N D (fun _ => 1)
      (labelPrice p.radius α D) := by
  refine ⟨unit_charge ht e p,by omega,fun _ => zero_le_one,rfl,(labelPrice_pos _ _ _).le,?_⟩
  intro i j hj hu a z
  obtain _|k := j
  · omega
  refine ⟨labelPrice p.radius α D / 2,fun v => ?_,by ring_nf; exact le_rfl⟩
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  exact (s.free_point (by omega : shortEnd u < k) (by omega) dir a (walk_zero ht e p w v z)).trans
    (labelPrice_le _ hj s.plan.wide.alpha le_rfl)

end LinearCycles.Pieces
end
