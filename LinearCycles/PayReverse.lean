module

public import LinearCycles.PayProduct

/-! For a product read in reverse, sum over the vertex at the split and use the uniform bound on the column of the new piece. -/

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

theorem pay_endpoint (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (τ : List (Letters X p) → ℝ) (i : ℕ) (g : Aut X) (P : WordTest X p) (f : V → ℝ) :
    (model ht e p w).keptAvg i (fun x => τ x * P g x * f (g • endpoint ht e x)) =
      ∑ b, forwardPay ht e w τ i g (endsAt ht e b P) * f b := by
  let D := model ht e p w
  simp only [forwardPay,← kept_right]
  rw [← D.kept_sum i univ (fun b x => τ x * endsAt ht e b P g x * f b)]
  apply D.kept_congr
  intro x _
  simp [endsAt,atVertex,mul_ite,ite_mul]

variable (s : Selected ht e p α ε H C u L b₀ w R)
variable (hc : ChargeFactor ht e τ) (hp : ∀ g x, 0 ≤ P g x) (hq : ∀ g x, 0 ≤ Q g x)
variable (hu : ∀ g x, 0 ≤ U g x) (hl : i+j < R)
    (he : ∀ g x y, x.length = i → y.length = j →
      U g (x++y) = P g x * Q (g * frame ht e x) y)
include s hc hp hq hu hl he

theorem Selected.point_product (hn : Covariant ht e Q) (g : Aut X) (v : V) :
    forwardPay ht e w τ (i+j) g (endsAt ht e v U) ≤
      2 * ∑ b, forwardPay ht e w τ i g (endsAt ht e b P) *
        forwardPay ht e w τ j (shift ht e b) (endsAt ht e v Q) := by
  let D := model ht e p w
  have h₁ : ∀ g x, 0 ≤ endsAt ht e v Q g x := fun _ _ => mul_nonneg (hq _ _) (atVertex_unit _ _).1
  have h₂ : ∀ g x, 0 ≤ endsAt ht e v U g x := fun _ _ => mul_nonneg (hu _ _) (atVertex_unit _ _).1
  refine (s.pay_product hc hp h₁ h₂ hl ?_ g).trans_eq ?_
  · intro g x y hx hy
    rw [endsAt,endsAt,he g x y hx hy,endpoint_append,mul_smul,mul_assoc]
  rw [← pay_endpoint ht e w τ i g P (fun b => forwardPay ht e w τ j (shift ht e b) (endsAt ht e v Q))]
  apply congrArg (2 * ·)
  apply D.kept_congr
  intro x _
  rw [aligned_cost w hc (hn.ends v),mul_smul]
  rfl

theorem Selected.reverse_product (hn : Covariant ht e Q)
    (hb : ∀ b, reversePay ht e w τ i b P ≤ c₀) (v : V) :
    reversePay ht e w τ (i+j) v U ≤
      2 * (reversePay ht e w τ j v Q * c₀) := by
  refine le_trans (sum_le_sum fun a _ =>
    s.point_product hc hp hq hu hl he hn (shift ht e a) v) ?_
  rw [← Finset.mul_sum,sum_comm,reversePay,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num)
  intro b _
  rw [← Finset.sum_mul,mul_comm _ c₀]
  exact mul_le_mul_of_nonneg_right (hb b) (forwardPay_nn hc w _ (fun x =>
    mul_nonneg (hq _ _) (atVertex_unit _ _).1) _)

end LinearCycles.Pieces
end
