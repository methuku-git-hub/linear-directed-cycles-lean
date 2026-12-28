module

public import LinearCycles.FamilyTests

/-! A valid mark in an individual disclosure is an actual visit, at an absolute position to which the deep-slot estimate applies. -/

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
variable {offset : I → ℕ} {a₄ : I}
variable {qL qR : ℝ}
variable {θ : ℝ} {I' : Type} {U' : Finset I'} {z' : I' → V}
variable {Y : TransCut X p R c → Finset (Place p)}
open Filter
variable {F₀ : ℕ} {I₀ : ℝ}
open Guards
variable {D₂ : ℕ} {B₀ : Finset (Place p × V)}
variable {Y₀ : CutWord X p R c → Finset (Place p)}
variable {w₀ : CutWord X p R c → ℝ}

def assignment (ht : VertexTransitive X) (e : V) (g : Aut X)
    (B₀ : Finset (Place p × V)) (o : CutWord X p R c) :=
  classMarks ht e B₀ (fun m => m.1.1) (fun m => m.1.2) Prod.snd g o

def gain (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (g : Aut X) (i j : ℕ)
    (ω t : ℝ) (U : Finset I') (z : I' → V) (o : CutWord X p R c) :=
  exp (t/2 * overlapSum (walkMetric ht e p w) ω U z (coreSlots p R i j) (coreMap ht e g o))

variable (h : CoreClass ht e p R c w C n (i,j) A) (hy : ∀ o, Y₀ o ⊆ (h.sites N g).deep)
    (ha : (guardSlots (h.sites N g) Y₀ o).valid (spacing N) B₀)
include h ha

theorem CoreClass.assignment_eq : assignment ht e g B₀ o = 1 := by
  refine prod_eq_one fun m hm => ?_
  have he : recording ht e p g (List.ofFn o.2) m.1.1 m.1.2 = m.2 := (ha.1 _ hm).2
  rw [atVertex,ite_eq_left he]

theorem CoreClass.guard_apart : Apart B₀ (fun m => m.1.1) (deepWidth N) := by
  intro a h₁ b h₂ hn
  have he := ha.2 a h₁ b h₂ hn
  simp only [guardSlots,Guards.spacing] at he ⊢
  omega

include hy in
theorem CoreClass.guard_deep :
    ∀ m ∈ B₀, i + deepWidth N ≤ m.1.1 ∧ m.1.1 + 1 + deepWidth N ≤ R-j := by
  intro m hm
  have hu := hy o (ha.1 _ hm).1
  have he : i + deepWidth N ≤ m.1.1 ∧ m.1.1 < R-(j+deepWidth N) :=
    mem_Ico.mp (mem_product.mp hu).1
  omega

omit ha in
theorem CoreClass.valid_weight (hw : ∀ o, 0 ≤ w₀ o)
    (hf : ∀ o, w₀ o ≤ (h.sites N g).law.mass o * gain ht e w g i j ω t U' z' o)
    (o : CutWord X p R c) :
    (beginPrices (h.sites N g) Y₀ N hw o).value B₀ ≤
      (h.sites N g).law.mass o * (assignment ht e g B₀ o * gain ht e w g i j ω t U' z' o) := by
  simp only [beginPrices,Prices.initial]
  split
  next hv =>
    rw [h.assignment_eq hv,one_mul]
    exact hf _
  exact mul_nonneg ((h.sites N g).law.nonneg o) (mul_nonneg
    (markedAt_unit _ _ _ _ _ _ _ _ _).1 (exp_pos _).le)

end LinearCycles.Pieces
end
