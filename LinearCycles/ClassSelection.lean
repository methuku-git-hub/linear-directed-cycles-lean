module

public import LinearCycles.ExteriorBudget

/-! An exterior is chosen from the actual cut law with reciprocal polynomial discarded mass. The bound on the density holds against every admissible enlargement. -/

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

def omitted (R : ℕ) := 1/(R:ℝ)^10
def penalty (d : ℕ × ℕ) := outsidePenalty d.1 d.2
def classLimit (R C n : ℕ) :=
  exteriorBudget R n * exp (penalty (n,n)) * (16*(R:ℝ)^C)

abbrev CoreClass (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (c : Window)
    (w : Edge X → ℝ) (C n : ℕ) (d : ℕ × ℕ) (A : Finset (CutWord X p R c)) :=
  Good (cutLaw ht e p R c w).mass (cutExterior ht e p R c) (cutPrice ht e p R c w)
    penalty (zones R n) (classLimit R C n) (omitted R) d A

structure CoreFamily (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (c : Window)
    (w : Edge X → ℝ) (C n : ℕ) (S : Finset ((ℕ × ℕ) × Finset (CutWord X p R c))) : Prop where
  data : ∀ z ∈ S, z.2 ⊆ cutSupport ht e p R c w ∧ CoreClass ht e p R c w C n z.1 z.2
  disjoint : ∀ z ∈ S, ∀ y ∈ S, z ≠ y → Disjoint z.2 y.2
  total : 1 ≤ omitted R + ∑ z ∈ S, Extraction.mass (cutLaw ht e p R c w).mass z.2

theorem Selected.select_classes (s : Selected ht e p α ε H C u L b₀ w R)
    (hc : c.left < R) (hn : 0 < n) (hu : n+n < R) :
    ∃ S, CoreFamily ht e p R c w C n S := by
  obtain ⟨S,hs⟩ := (s.exterior_scheme hc hn hu).extract penalty
    (by unfold omitted; positivity : 0 ≤ omitted R) Subset.rfl
  have hh := hs.total
  rw [cutSupport_full] at hh
  exact ⟨S,hs.blocks,hs.disjoint,hh⟩

end LinearCycles.Pieces
end
