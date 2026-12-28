module

public import LinearCycles.MarkExterior

/-! Joint estimate for marked slots in a single half of a selected core, for any fixed translation. Each mark pays one label price. -/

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

theorem CoreClass.half_marks (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A) (hf : FitsCore R c (i,j))
    (slotNo : I → Fin (p.radius+3)) (label : I → V) (g : Aut X) (dir : Bool)
    (hd : 1 ≤ D) (hs : Apart U₀ pos D)
    (hp : ∀ a ∈ U₀, i ≤ pos a ∧ pos a < R-j)
    (hm : ∀ a ∈ U₀, D ≤ fromEnd dir i (R-j) (pos a) ∧
      2 * fromEnd dir i (R-j) (pos a) ≤ R-(i+j)+1) :
    classMean (cutLaw ht e p R c w) A (classMarks ht e U₀ pos slotNo label g) ≤
      2 * (labelPrice p.radius α D)^U₀.card := by
  rcases U₀.eq_empty_or_nonempty with rfl|he
  · have hh : classMarks ht e ∅ pos slotNo label g (R := R) (c := c) = fun _ => 1 := by
      funext z; simp [classMarks,markedAt]
    rw [hh,class_const h.pos]
    norm_num
  obtain ⟨o,ho⟩ := show A.Nonempty by
    by_contra! he'
    have hh := h.pos
    simp [he',Extraction.mass] at hh
  let d := fun a => fromEnd dir i (R-j) (pos a)
  let m := U₀.sup d
  obtain ⟨b,hb,hmax⟩ := exists_max_image U₀ d he
  have he' : m = d b := le_antisymm (Finset.sup_le hmax) (le_sup hb)
  have hu : D ≤ m ∧ 2*m ≤ R-(i+j)+1 := by rw [he']; exact hm b hb
  have h₂ : i+j+2 ≤ R := hf.two (by have := s.scale.2; omega)
  let y := fun a => g⁻¹ • label a
  have hl := h.mark_mean s ho slotNo y dir hp (by omega : 0 < m) (by omega)
    (fun a ha => le_sup (f := d) ha)
  have hh := s.core_labels dir hu.2 (by omega : m < R) hd
  refine le_trans (le_of_eq (class_congr ?_)) (hl.trans (mul_le_mul_of_nonneg_left
    (hh.product s slotNo y (by omega) _ (hs.from_end dir hp)
      (fun a ha => ⟨(hm a ha).1,le_sup (f := d) ha⟩)) (by norm_num)))
  intro z _
  exact markedAt_pull ht e slotNo label g _

end LinearCycles.Pieces
end
