module

public import LinearCycles.SiteSizes
public import LinearCycles.ClassSites
public import LinearCycles.VisitBall

/-! Apply the site estimates uniformly to every selected exterior and translation. The ball count holds on the support of each conditional law. -/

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
variable {D₂ : ℕ}

theorem classLaw_support {Ω : Type} [Fintype Ω] {P : Law Ω} {A : Finset Ω}
    {h : 0 < Extraction.mass P.mass A} {o : Ω} (ho : 0 < (classLaw P A h).mass o) :
    o ∈ A ∧ 0 < P.mass o := by
  simp only [classLaw] at ho
  split at ho
  next h' => exact ⟨h',(div_pos_iff_of_pos_right h).mp ho⟩
  exact False.elim (lt_irrefl _ ho)

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (h : CoreClass ht e p R c w C n (i,j) A)
include s h

theorem CoreClass.prepared (hs : Sites.Scale (p.radius+3) D₂ N)
    (hr : R ≤ N) (g : Aut X) : (h.sites N g).Prepared (p.radius+3) D₂ N := by
  refine ⟨hs,?_,?_,?_⟩
  · change (coreSlots p R i j).card ≤ N*(p.radius+3)
    rw [coreSlots,card_product,card_univ,Fintype.card_fin,Nat.card_Ico]
    exact Nat.mul_le_mul_right _ (by omega)
  · have he := end_count p R i j (deepWidth N)
    rw [card_sdiff_of_subset (deep_subset _ _ _ _ _)] at he
    let _ : DecidableEq (Place p) := fun _ _ => Classical.propDecidable _
    rw [card_sdiff_of_subset (h.sites N g).inside]
    exact he
  exact fun a ha v => (h.point_bound s N g a ha v).trans hs.small

theorem CoreClass.admissible (ho : 0 < (h.sites N g).law.mass o) :
    LinearVisits (walkMetric ht e p w) (h.sites N g).slots ((h.sites N g).visit o)
      (((p.cutoff:ℝ)+2/p.beta)*((p.radius+3:ℕ):ℝ)) := by
  have hp := (classLaw_support (h := h.pos) ho).2
  have hu : o ∈ cutSupport ht e p R c w := mem_filter.mpr ⟨mem_univ _,hp⟩
  intro v t ht'
  refine s.ball_visits (v := v) (cutSupport_word hu) g ht' _ ?_
  intro a ha
  obtain ⟨hl,hv⟩ := mem_filter.mp ha
  have hh : a.1 < R-j := (mem_Ico.mp (mem_product.mp hl).1).2
  exact ⟨by omega,hv⟩

theorem CoreClass.initial_loss (hs : Sites.Scale (p.radius+3) D₂ N)
    (hr : R ≤ N) (g : Aut X) :
    1 - ∑ o, (h.sites N g).start N D₂ o ≤ ((N:ℝ)^(2*D₂-3))⁻¹ :=
  (h.prepared s hs hr g).loss

end LinearCycles.Pieces
end
