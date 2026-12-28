module

public import LinearCycles.ChargeSplit

/-! A visit budget bounds the mean test of the new encounter uniformly in the boundary vertex. The cost may depend on how many pieces have already been read. The inequality on successive coefficients makes it summable. -/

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

structure VisitBudget (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (τ : List (Letters X p) → ℝ) (dir : Bool) (N D : ℕ) (M : ℝ)
    (f : V → ℝ) (β J : ℕ → ℝ) : Prop where
  factor : ChargeFactor ht e τ
  nn : ∀ v, 0 ≤ f v
  cap : ∀ g (x : List (Letters X p)) i, readHits ht e f dir g x i ≤ M
  large : 1 ≤ M
  gap : 1 ≤ D
  scales : ∀ i, 0 ≤ β i
  start : β 0 = 1
  prices : ∀ i, 0 ≤ J i
  budget : Encounters.tail J D N ≤ 1/2
  edge : ∀ i j, D ≤ j → i+j ≤ N → ∃ t : ℝ,
    (∀ v, readPay ht e w τ dir j v (edgeHit ht e p f dir) ≤ t) ∧ 2*β (i+j)*t ≤ β i*J j

def paidHit (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (τ : List (Letters X p) → ℝ) (dir : Bool) (D : ℕ) (M : ℝ)
    (f : V → ℝ) (β : ℕ → ℝ) (v : V) (i : ℕ) :=
  β i * readPay ht e w τ dir i v (hitCharge ht e p M D f dir i)

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (h : VisitBudget ht e w τ dir N D M f β J) (hl : N < R)
include h

theorem VisitBudget.nonneg (v : V) (m : ℕ) :
    0 ≤ paidHit ht e w τ dir D M f β v m :=
  mul_nonneg (h.scales m) (readPay_nn h.factor w dir v (hitCharge_nn ht e h.nn p M D dir m) _)

theorem VisitBudget.zero (v : V) : paidHit ht e w τ dir D M f β v 0 = 3 := by
  have he : hitCharge ht e p M D f dir 0 = fun _ _ => (3:ℝ) := by
    funext g x; simp only [hitCharge,charge_start]
  rw [paidHit,h.start,one_mul,he,readPay_zero h.factor]

theorem VisitBudget.short (v : V) (hi : 0 < m) (hm : m < D) :
    paidHit ht e w τ dir D M f β v m = 0 := by
  have he : hitCharge ht e p M D f dir m = fun _ _ => (0:ℝ) := by
    funext g x
    rw [hitCharge,Encounters.charge,ite_eq_right hi.ne',ite_eq_right (not_le.mpr hm)]
  rw [paidHit,he]
  cases dir <;> simp [readPay,reversePay,endsAt,forwardPay,kept_zero]

include s hl

theorem VisitBudget.charge_step (v : V) (hj : D ≤ j) (hn : i+j ≤ N) :
    β (i+j) * readPay ht e w τ dir (i+j) v (nextHit ht e p M D f dir i) ≤
      paidHit ht e w τ dir D M f β v i * J j := by
  obtain ⟨t,ht',he⟩ := h.edge i j hj hn
  have hp : 0 < j := h.gap.trans hj
  have hf := h.nn
  have hh : readPay ht e w τ dir (i+j) v (nextHit ht e p M D f dir i) ≤
      2 * (readPay ht e w τ dir i v (hitCharge ht e p M D f dir i) * t) := by
    have hu : ∀ g x, 0 ≤ nextHit ht e p M D f dir i g x :=
      fun _ _ => mul_nonneg (hitCharge_nn ht e hf p M D dir i _ _) (edge_nn ht e hf p dir _ _)
    cases dir
    · rw [Nat.add_comm i j]
      exact s.reverse_product h.factor (edge_nn ht e hf p false) (hitCharge_nn ht e hf p M D false i)
        hu (by omega) (fun g x y hx hy => hit_reverse ht e M D f g (hp.trans_eq hx.symm) hy)
        (charge_covariant _ _ _ _ _ _ _ _) ht' v
    exact s.forward_product h.factor (hitCharge_nn ht e hf p M D true i) (edge_nn ht e hf p true)
      hu (hn.trans_lt hl) (fun g x y hx hy => hit_forward ht e M D f g hx (hp.trans_eq hy.symm))
      (edge_covariant _ _ _ _ _) ht' _
  have hu := readPay_nn h.factor w dir v (hitCharge_nn ht e h.nn p M D dir i) i
  refine (mul_le_mul_of_nonneg_left hh (h.scales _)).trans ?_
  unfold paidHit
  linarith only [mul_le_mul_of_nonneg_right he hu]

end LinearCycles.Pieces
end
