module

public import LinearCycles.HalfMoment
public import Mathlib.Algebra.BigOperators.Intervals

/-! Combine the two sides by convexity. The halves can be unequal. This step uses no independence between them. -/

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

theorem exp_mid (a b : ℝ) : exp ((a+b)/2) ≤ (1/2) * (exp a + exp b) := by
  have he := sq_nonneg (exp (a/2) - exp (b/2))
  rw [sub_sq,sq,sq,mul_assoc,← exp_add,← exp_add,← exp_add,
    add_halves,add_halves,← add_div] at he
  linarith

omit [Fintype V] in
theorem count_split (ht : VertexTransitive X) (e : V) (f : V → ℝ) (o : CutWord X p R c)
    (h : i+j+k+l = R) :
    coreCount ht e i j f true (R-(i+j)) o =
      coreCount ht e i j f true k o + coreCount ht e i j f false l o := by
  let x := List.ofFn o.2
  let y := part x i (R-j)
  let g := frame ht e (x.take i)
  have hy : y.length = k+l := by
    rw [show y = part x i (R-j) from rfl,part_length _ _ (by simp [x])]
    omega
  change Encounters.total (readHits ht e f true g y) _ =
    Encounters.total (readHits ht e f true g y) k + Encounters.total (readHits ht e f false g y) l
  unfold Encounters.total
  rw [show R-(i+j) = k+l by omega,sum_range_add,← sum_range_reflect
    (fun m => readHits ht e f false g y (m+1)) l]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro m hm
  have := mem_range.mp hm
  simp only [readHits,readIndex,ite_true,Bool.false_eq_true,ite_false,hy,
    Nat.add_sub_cancel,show k+l-(l-1-m+1) = k+m by omega]

variable {J' : ℕ → ℝ}

theorem CoreClass.full_moment (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A) (he : i+j+k+l = R)
    (hk : 0 < k) (hl : 0 < l)
    (h₁ : CoreVisitBudget ht e p w true (R-(i+j)) k D M f J)
    (h₂ : CoreVisitBudget ht e p w false (R-(i+j)) l D M f J') :
    classMean (cutLaw ht e p R c w) A
      (fun z => exp (Encounters.rate M D / 2 * coreCount ht e i j f true (R-(i+j)) z)) ≤ 12 := by
  let P := cutLaw ht e p R c w
  let X₁ := fun z : CutWord X p R c => exp (Encounters.rate M D * coreCount ht e i j f true k z)
  let X₂ := fun z : CutWord X p R c => exp (Encounters.rate M D * coreCount ht e i j f false l z)
  have ha : classMean P A X₁ ≤ 12 := h.half_moment s h₁ (by omega)
  have hb : classMean P A X₂ ≤ 12 := h.half_moment s h₂ (by omega)
  refine le_trans (b := classMean P A (fun z => (1/2) * (X₁ z + X₂ z))) (class_mono ?_) ?_
  · intro z _
    rw [count_split ht e f z he,div_mul_eq_mul_div,mul_add]
    exact exp_mid _ _
  rw [class_scale,class_add]
  linarith

end LinearCycles.Pieces
end
