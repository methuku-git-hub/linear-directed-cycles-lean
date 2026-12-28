module

public import LinearCycles.CoreMean

/-! Every one-sided core count with the given visit budget has exponential moment at most twelve, independently of the length or exterior. -/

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

def coreCount (ht : VertexTransitive X) (e : V) (i j : ℕ) (f : V → ℝ) (dir : Bool)
    (N : ℕ) (o : CutWord X p R c) := Encounters.total (coreHits ht e i j f dir o) N

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A)
    (hb : CoreVisitBudget ht e p w dir (R-(i+j)) N D M f J)
    (hl : i+j+N < R)
include s h hb hl

theorem CoreClass.half_moment :
    classMean (cutLaw ht e p R c w) A (fun z =>
      exp (Encounters.rate M D * coreCount ht e i j f dir N z)) ≤ 12 := by
  obtain ⟨o,ho⟩ := show A.Nonempty by
    by_contra! he
    have hh := h.pos
    simp [he,Extraction.mass] at hh
  let P := cutLaw ht e p R c w
  let F := coreCharge ht e i j M D f dir (R := R) (p := p) (c := c)
  let Z := paidHit ht e w (taxWeight (p := p) ht e w) dir D M f (coreScale p (R-(i+j)))
    (boundaryVertex ht e i j dir o)
  refine le_trans (b := classMean P A (fun x => ∑ m ∈ Finset.range (N+1), F m x)) ?_ ?_
  · exact class_mono fun x _ => hb.delay (frame ht e ((List.ofFn x.2).take i))
      (part (List.ofFn x.2) i (R-j)) N
  rw [class_sum]
  refine le_trans (b := ∑ m ∈ Finset.range (N+1), 2 * Z m)
    (sum_le_sum fun m hm => h.mean_charge s hb ho hl (Nat.le_of_lt_succ (mem_range.mp hm))) ?_
  rw [← Finset.mul_sum]
  have hh : ∑ m ∈ Finset.range (N+1), Z m ≤ 6 := hb.six s (by omega) _
  linarith

end LinearCycles.Pieces
end
