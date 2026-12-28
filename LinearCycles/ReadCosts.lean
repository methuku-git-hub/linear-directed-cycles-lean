module

public import LinearCycles.ConditionalDistance
public import LinearCycles.DelayedSum

/-! Weighted means of a test on a word with an initial frame. In one direction prescribe the starting vertex. In the other prescribe the final vertex and sum over starting vertices. -/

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

abbrev WordTest (X : Digraph V) (p : Plan) := Aut X → List (Letters X p) → ℝ

def Covariant (ht : VertexTransitive X) (e : V) (P : WordTest X p) :=
  ∀ (g : Aut X) (x : List (Letters X p)), P (shift ht e (g • e)) (readFrom ht e g x) = P g x

structure ChargeFactor (ht : VertexTransitive X) (e : V) (τ : List (Letters X p) → ℝ) : Prop where
  nn : ∀ x, 0 ≤ τ x
  empty : τ [] = 1
  split : ∀ x y, τ (x++y) ≤ τ x * τ y
  inv : ∀ g x, τ (readFrom ht e g x) = τ x
  free : FreeTag τ

def forwardPay (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (τ : List (Letters X p) → ℝ) (m : ℕ) (g : Aut X) (P : WordTest X p) :=
  (model ht e p w).keptAvg m (fun x => τ x * P g x)

def endsAt (ht : VertexTransitive X) (e v : V) (P : WordTest X p) : WordTest X p :=
  fun g x => P g x * atVertex v (g • endpoint ht e x)

def reversePay (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (τ : List (Letters X p) → ℝ) (m : ℕ) (v : V) (P : WordTest X p) :=
  ∑ b, forwardPay ht e w τ m (shift ht e b) (endsAt ht e v P)

def readPay (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (τ : List (Letters X p) → ℝ) (dir : Bool) (m : ℕ) (v : V) (P : WordTest X p) :=
  if dir then forwardPay ht e w τ m (shift ht e v) P else reversePay ht e w τ m v P

omit [Fintype V] in
theorem Covariant.ends (h : Covariant ht e P) (v : V) :
    Covariant ht e (endsAt ht e v P) := by
  intro g x
  rw [endsAt,endsAt,h,aligned_end]

theorem aligned_cost (w : Edge X → ℝ) (ht' : ChargeFactor ht e τ) (hp : Covariant ht e P)
    (m : ℕ) (g : Aut X) :
    forwardPay ht e w τ m g P = forwardPay ht e w τ m (shift ht e (g • e)) P := by
  unfold forwardPay
  rw [← aligned_mean ht e g w m (fun x => τ x * P (shift ht e (g • e)) x)]
  exact kept_congr _ fun x _ => by rw [ht'.inv,hp]

theorem tax_charge (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ) :
    ChargeFactor ht e (fun x => exp (-(model ht e p w).tax x)) := by
  let D := model ht e p w
  refine ⟨fun _ => (exp_pos _).le,?_,tax_factors ht e w,?_,?_⟩
  · change exp (-taxSum (mark (p := p) (X := X)) []) = 1
    simp [taxSum]
  · intro g x
    rw [← inside_eq,inside_read,inside_eq ht e w]
  intro x a t u
  have hf : FreeTag D.tax := free_tax (mark (p := p) (X := X))
  exact congrArg (fun v : ℝ => exp (-v)) (hf x a t u)

omit [Fintype V] in
theorem unit_charge (ht : VertexTransitive X) (e : V) (p : Plan) :
    ChargeFactor ht e (fun _ : List (Letters X p) => 1) :=
  ⟨fun _ => zero_le_one,rfl,fun _ _ => by norm_num,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

end LinearCycles.Pieces
end
