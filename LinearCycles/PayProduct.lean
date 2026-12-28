module

public import LinearCycles.ReadLinear

/-! Peel off one factor from the end of a word test. This form still records the starting frame of the second word. -/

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

variable (s : Selected ht e p α ε H C u L b₀ w R)
variable (hc : ChargeFactor ht e τ) (hp : ∀ g x, 0 ≤ P g x) (hq : ∀ g x, 0 ≤ Q g x)
variable (hu : ∀ g x, 0 ≤ U g x) (hl : i+j < R)
    (he : ∀ g x y, x.length = i → y.length = j →
      U g (x++y) = P g x * Q (g * frame ht e x) y)
include s hc hp hq hu hl he

theorem Selected.pay_product (g : Aut X) :
    let D := model ht e p w
    forwardPay ht e w τ (i+j) g U ≤
      2 * D.keptAvg i (fun x => τ x * P g x * forwardPay ht e w τ j (g * frame ht e x) Q) := by
  let D := model ht e p w
  refine (D.kept_split s.advance.1 s.plan.bounds.small hl (F := fun z => τ z * U g z)
    (fun z => mul_nonneg (hc.nn _) (hu _ _))).trans ?_
  refine mul_le_mul_of_nonneg_left (D.kept_mono ?_) (by norm_num)
  intro x hx
  rw [forwardPay,← D.kept_scale]
  refine D.kept_mono fun y hy => ?_
  rw [he _ _ _ hx hy]
  exact (mul_le_mul_of_nonneg_right (hc.split x y) (mul_nonneg (hp _ _) (hq _ _))).trans_eq
    (by ring)

theorem Selected.forward_product (hn : Covariant ht e Q)
    (hb : ∀ b, forwardPay ht e w τ j (shift ht e b) Q ≤ c₀) (g : Aut X) :
    forwardPay ht e w τ (i+j) g U ≤
      2 * (forwardPay ht e w τ i g P * c₀) := by
  let D := model ht e p w
  refine (s.pay_product hc hp hq hu hl he g).trans ?_
  rw [forwardPay,← D.kept_right]
  refine mul_le_mul_of_nonneg_left (D.kept_mono ?_) (by norm_num)
  intro x _
  exact mul_le_mul_of_nonneg_left ((aligned_cost w hc hn j _).trans_le (hb _))
    (mul_nonneg (hc.nn _) (hp _ _))

end LinearCycles.Pieces
end
