module

public import LinearCycles.ReadCosts

/-! Linearity, monotonicity and the constant at length zero for both reading conventions. -/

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
variable {I : Type}

theorem readPay_sum (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (τ : List (Letters X p) → ℝ) (dir : Bool) (n : ℕ) (v : V)
    (s : Finset I) (P : I → WordTest X p) :
    readPay ht e w τ dir n v (fun g x => ∑ i ∈ s, P i g x) =
      ∑ i ∈ s, readPay ht e w τ dir n v (P i) := by
  let D := model ht e p w
  cases dir
  · simp only [readPay,Bool.false_eq_true,ite_false,reversePay,forwardPay,endsAt,Finset.sum_mul,
      Finset.mul_sum]
    rw [sum_comm (s := s)]
    exact sum_congr rfl fun b _ => D.kept_sum _ _ (fun i x =>
      τ x * (P i (shift ht e b) x * atVertex v (shift ht e b • endpoint ht e x)))
  simp only [readPay,ite_true,forwardPay,Finset.mul_sum]
  exact D.kept_sum _ _ (fun i x => τ x * P i (shift ht e v) x)

variable (hc : ChargeFactor ht e τ)
include hc

theorem forwardPay_mono (w : Edge X → ℝ) (g : Aut X)
    (h : ∀ x, x.length = n → P g x ≤ Q g x) :
    forwardPay ht e w τ n g P ≤ forwardPay ht e w τ n g Q :=
  kept_mono _ fun x hx => mul_le_mul_of_nonneg_left (h x hx) (hc.nn x)

theorem readPay_mono (w : Edge X → ℝ) (dir : Bool) (v : V)
    (h : ∀ g x, x.length = n → P g x ≤ Q g x) :
    readPay ht e w τ dir n v P ≤ readPay ht e w τ dir n v Q := by
  cases dir
  · exact sum_le_sum fun b _ => forwardPay_mono hc w _ fun x hx =>
      mul_le_mul_of_nonneg_right (h _ x hx) (atVertex_unit _ _).1
  exact forwardPay_mono hc w _ (h _)

theorem forwardPay_nn (w : Edge X → ℝ) (g : Aut X)
    (h : ∀ x, 0 ≤ P g x) (n : ℕ) : 0 ≤ forwardPay ht e w τ n g P :=
  kept_nn _ _ fun x => mul_nonneg (hc.nn x) (h x)

theorem readPay_nn (w : Edge X → ℝ) (dir : Bool) (v : V)
    (h : ∀ g x, 0 ≤ P g x) (n : ℕ) : 0 ≤ readPay ht e w τ dir n v P := by
  cases dir
  · exact sum_nonneg fun _ _ => forwardPay_nn hc w _ (fun _ =>
      mul_nonneg (h _ _) (atVertex_unit _ _).1) _
  exact forwardPay_nn hc w _ (h _) _

theorem readPay_zero (w : Edge X → ℝ) (dir : Bool) (v : V) (c : ℝ) :
    readPay ht e w τ dir 0 v (fun _ _ => c) = c := by
  let D := model ht e p w
  have hp : 0 < D.sigma 0 := by simp [sigma,total_zero]
  have hu (g : Aut X) (P : WordTest X p) : forwardPay ht e w τ 0 g P = P g [] := by
    refine Eq.trans (D.kept_congr ?_) (D.kept_const hp (P g []))
    intro x hx
    rw [List.length_eq_zero_iff.mp hx,hc.empty,one_mul]
  cases dir
  · simp only [readPay,Bool.false_eq_true,ite_false,reversePay,hu,endsAt,endpoint,frame,
      List.map_nil,List.prod_nil,one_smul,shift_eq,← Finset.mul_sum,atVertex_sum,mul_one]
  exact hu (shift ht e v) (fun _ _ => c)

end LinearCycles.Pieces
end
