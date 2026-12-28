module

public import LinearCycles.OutsidePrice
public import LinearCycles.ExteriorBlocks
public import LinearCycles.CutEnvelope

/-! Keep the index of the initial cut alongside the exterior. The second cut and a common translation may be sampled independently after selecting the class. -/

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

def cutSupport (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (c : Window) (w : Edge X → ℝ) :=
  univ.filter (fun z => 0 < (cutLaw ht e p R c w).mass z)

def cutExterior (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (c : Window)
    (d : ℕ × ℕ) (o : CutWord X p R c) :=
  (o.1,exterior ht e d.1 d.2 (List.ofFn o.2))

def cutPrice (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (c : Window) (w : Edge X → ℝ)
    (d : ℕ × ℕ) (E : Fin (c.left+1) × Outside X p) :=
  E.2.price ht e w (R-(d.1+d.2))

theorem cutSupport_pos (ho : o ∈ cutSupport ht e p R c w) :
    0 < (cutLaw ht e p R c w).mass o := (mem_filter.mp ho).2

theorem cutSupport_full (ht : VertexTransitive X) (e : V) (p : Plan) (R : ℕ) (c : Window)
    (w : Edge X → ℝ) :
    Extraction.mass (cutLaw ht e p R c w).mass (cutSupport ht e p R c w) = 1 := by
  let P := cutLaw ht e p R c w
  refine Eq.trans (sum_subset (filter_subset _ _) ?_) P.norm
  exact fun x _ hx => le_antisymm (le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
    (P.nonneg _)

theorem cutSupport_word (ho : o ∈ cutSupport ht e p R c w) :
    ((model ht e p w).terminalLaw R).mass o.2 ≠ 0 :=
  joint_support _ (scores (level ht e p R c w) c.incline) (cutSupport_pos ho).ne'

theorem cutExterior_le (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (h : ∀ z ∈ A, cutExterior ht e p R c d z = Z) :
    Extraction.mass (cutLaw ht e p R c w).mass A ≤
      ((model ht e p w).terminalLaw R).prob (fun x => exterior ht e d.1 d.2 (List.ofFn x) = Z.2) := by
  let P := (model ht e p w).terminalLaw R
  have hi : Set.InjOn Prod.snd (↑A : Set (CutWord X p R c)) := by
    intro x hx y hy he
    have hh := congrArg Prod.fst ((h x hx).trans (h y hy).symm)
    exact Prod.ext hh he
  rw [Law.prob_sum,← sum_filter]
  have hs : A.image Prod.snd ⊆ univ.filter (fun x => exterior ht e d.1 d.2 (List.ofFn x) = Z.2) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd (h y hy)⟩
  refine le_trans (b := ∑ x ∈ A.image Prod.snd, P.mass x) ?_
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => P.nonneg _))
  rw [sum_image hi]
  exact sum_le_sum fun x _ => joint_le P (scores (level ht e p R c w) c.incline) c.pos x

end LinearCycles.Pieces
end
