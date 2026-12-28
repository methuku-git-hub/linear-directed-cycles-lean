module

public import LinearCycles.SiteDiscard
public import LinearCycles.PositiveLevels

/-! The site law for an exterior class is its genuine conditional distribution, retaining zero mass elsewhere. The common scale sets the depth at both ends. -/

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

def classLaw {Ω : Type} [Fintype Ω] (P : Law Ω) (A : Finset Ω)
    (h : 0 < Extraction.mass P.mass A) : Law Ω where
  mass o := if o ∈ A then P.mass o / Extraction.mass P.mass A else 0
  nonneg o := by split <;> [exact div_nonneg (P.nonneg _) h.le; exact le_rfl]
  norm := by
    rw [← sum_filter,show univ.filter (fun o => o ∈ A) = A by ext; simp,← Finset.sum_div]
    exact div_self h.ne'

theorem classLaw_mean {Ω : Type} [Fintype Ω] (P : Law Ω) (A : Finset Ω)
    (h : 0 < Extraction.mass P.mass A) (f : Ω → ℝ) :
    (classLaw P A h).mean f = classMean P A f := by
  simp only [Law.mean,classLaw,ite_mul,zero_mul,div_mul_eq_mul_div]
  rw [← sum_filter,show univ.filter (fun o => o ∈ A) = A by ext; simp,← Finset.sum_div]
  rfl

theorem deep_subset (p : Plan) (R i j k : ℕ) :
    coreSlots p R (i+k) (j+k) ⊆ coreSlots p R i j := by
  intro a ha
  obtain ⟨hh,hv⟩ := mem_product.mp ha
  have := mem_Ico.mp hh
  exact mem_product.mpr ⟨mem_Ico.mpr (by omega),hv⟩

theorem end_count (p : Plan) (R i j k : ℕ) :
    (coreSlots p R i j \ coreSlots p R (i+k) (j+k)).card ≤ 2*k*(p.radius+3) := by
  rw [card_sdiff_of_subset (deep_subset _ _ _ _ _)]
  simp only [coreSlots,card_product,card_univ,Fintype.card_fin,Nat.card_Ico,← Nat.sub_mul]
  exact Nat.mul_le_mul_right _ (by omega)

variable (h : CoreClass ht e p R c w C n (i,j) A)

def CoreClass.sites (h : CoreClass ht e p R c w C n (i,j) A) (N : ℕ) (g : Aut X) :
    Sites.Family (CutWord X p R c) (Place p) V where
  law := classLaw (cutLaw ht e p R c w) A h.pos
  slots := coreSlots p R i j
  deep := coreSlots p R (i+deepWidth N) (j+deepWidth N)
  inside := deep_subset _ _ _ _ _
  visit := coreMap ht e g

include h
theorem CoreClass.point_bound (s : Selected ht e p α ε H C u L b₀ w R)
    (N : ℕ) (g : Aut X) : (h.sites N g).DeepBound (slotRate (deepWidth N)) := by
  intro a ha v
  obtain ⟨hl,hr⟩ := mem_Ico.mp (mem_product.mp ha).1
  change i+deepWidth N ≤ a.1 at hl
  change a.1 < R-(j+deepWidth N) at hr
  unfold Sites.Family.point
  simp only [CoreClass.sites,classLaw_mean]
  exact h.translated s hl (by omega) g a.2 v

end LinearCycles.Pieces
end
