module

public import LinearCycles.MarkSplit

/-! A per-mark price uniform in the preceding marks. Charge the interval through the last marked piece, so no cost for an unused tail is necessary. -/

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

structure LabelBudget (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (τ : List (Letters X p) → ℝ) (dir : Bool) (N D : ℕ) (β : ℕ → ℝ) (q : ℝ) : Prop where
  factor : ChargeFactor ht e τ
  gap : 1 ≤ D
  scales : ∀ i, 0 ≤ β i
  start : β 0 = 1
  price : 0 ≤ q
  edge : ∀ i j, D ≤ j → i+j ≤ N → ∀ a : Fin (p.radius+3), ∀ y, ∃ t : ℝ,
    (∀ v, readPay ht e w τ dir j v (edgePoint ht e p dir a y) ≤ t) ∧ 2*β (i+j)*t ≤ β i*q

def markedPay (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (τ : List (Letters X p) → ℝ) (dir : Bool) (β : ℕ → ℝ)
    (U : Finset I) (pos : I → ℕ) (slotNo : I → Fin (p.radius+3))
    (label : I → V) (v : V) (n : ℕ) :=
  β n * readPay ht e w τ dir n v (markTest ht e p U pos slotNo label dir)

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (h : LabelBudget ht e w τ dir N D β q₁)
    (slotNo : I → Fin (p.radius+3)) (label : I → V)
include h

theorem LabelBudget.zero (pos : I → ℕ) (v : V) :
    markedPay ht e w τ dir β ∅ pos slotNo label v 0 = 1 := by
  have he : markTest ht e p ∅ pos slotNo label dir = fun _ _ => 1 := by
    funext g x; simp only [markTest,prod_empty]
  rw [markedPay,h.start,one_mul,he,readPay_zero h.factor]

variable (hn : N < R)
include s hn

theorem LabelBudget.step (v : V) (ha : a₃ ∈ U₀)
    (hp : ∀ a ∈ U₀.erase a₃, 1 ≤ pos a ∧ pos a ≤ i)
    (hm : pos a₃ = i+j) (hj : D ≤ j) (hl : i+j ≤ N) :
    markedPay ht e w τ dir β U₀ pos slotNo label v (i+j) ≤
      markedPay ht e w τ dir β (U₀.erase a₃) pos slotNo label v i * q₁ := by
  obtain ⟨t,ht',he⟩ := h.edge i j hj hl (slotNo a₃) (label a₃)
  have hh : 0 < j := h.gap.trans hj
  have hu := marks_nn ht e p U₀ pos slotNo label dir
  have hg := marks_nn ht e p (U₀.erase a₃) pos slotNo label dir
  have hx : ∀ g x, 0 ≤ edgePoint ht e p dir (slotNo a₃) (label a₃) g x :=
    fun _ _ => (atVertex_unit _ _).1
  have hb : readPay ht e w τ dir (i+j) v (markTest ht e p U₀ pos slotNo label dir) ≤
      2 * (readPay ht e w τ dir i v (markTest ht e p (U₀.erase a₃) pos slotNo label dir) * t) := by
    cases dir
    · rw [Nat.add_comm i j]
      exact s.reverse_product h.factor hx hg hu (by omega)
        (fun g _ _ => mark_reverse ht e slotNo label g ha hp hm hh) (marks_covariant _ _ _ _ _ _ _ _) ht' v
    exact s.forward_product h.factor hg hx hu (by omega)
      (fun g _ _ => mark_forward ht e slotNo label g ha hp hm hh) (edgePoint_covariant _ _ _ _ _ _) ht' _
  refine (mul_le_mul_of_nonneg_left hb (h.scales _)).trans ?_
  unfold markedPay
  linarith only [mul_le_mul_of_nonneg_right he (readPay_nn h.factor w dir v hg i)]

end LinearCycles.Pieces
end
