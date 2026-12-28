module

public import LinearCycles.CoreSlots

/-! Conditional exponential moment of the overlap with a fixed comparison list. It holds for every fixed translating automorphism, exterior class and comparison list satisfying the metric ball count. -/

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
variable {I' Ω : Type} {U₁ : Finset I'} {z₂ : I' → V}

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A) (hf : FitsCore R c (i,j))
    (hv : LinearVisits (walkMetric ht e p w) U₀ z₁ B) (hb : 0 ≤ B)
    (hk : SufficientWait p.radius (1/400) B K)
include s h hf hv hb hk

theorem CoreClass.count_mean (b : ℕ) :
    classMean (cutLaw ht e p R c w) A
      (fun o => exp (ballRate p.radius K b * countNear (walkMetric ht e p w) U₀ z₁
        (coreSlots p R i j) (coreMap ht e 1 o) b)) ≤ 12 := by
  have hh := h.neighborhood_moment s hf hv hb hk b
  simp only [countNear,core_sum,ballRate]
  exact hh

theorem CoreClass.moment (hω : 0 < ω) (hω' : ω ≤ 1) (g : Aut X) :
    classMean (cutLaw ht e p R c w) A
      (fun o => exp (overlapRate p.radius K ω B * overlapSum (walkMetric ht e p w) ω U₀ z₁
        (coreSlots p R i j) (coreMap ht e g o))) ≤ 12 := by
  have hv' := hv.translated g
  have hh := hv'.soft_mean (walk_light ht e p w) (walk_symm ht e p w)
    hω hω' hb hk.1 h.pos (by norm_num : (1:ℝ) ≤ 12) (h.count_mean s hf hv' hb hk)
  refine le_trans (le_of_eq (class_congr ?_)) hh
  intro o _
  rw [coreMap,overlap_translate]
  rfl

end LinearCycles.Pieces
end
