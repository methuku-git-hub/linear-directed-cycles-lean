module

public import LinearCycles.FrozenClass

/-! Record both cuts and a uniform translate, retaining only a positive exterior class. This changes the total starting mass by at most the discarded probability times the graph order. -/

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

open Tests Sampling
variable {Λ : Finset ((ℕ × ℕ) × Finset (CutWord X p R c))}
namespace CoreFamily
variable (h : CoreFamily ht e p R c w C n Λ) (hf : ∀ z : Λ, FitsCore R c z.val.1)
    (a₀ : Fin (c.right+1))

def fixedCut (h : CoreFamily ht e p R c w C n Λ) (hf : ∀ z : Λ, FitsCore R c z.val.1)
    (a₀ : Fin (c.right+1)) : Paths X (cutAt ht e p R c w a₀) (Aut X × Λ) :=
  Paths.orbit (cut_stochastic ht e p R c w a₀) (fun z => (h.block z).pos.le) (h.upper hf a₀)

abbrev Record (X : Digraph V) (c : Window) (Λ : Finset T) :=
  (_ : Fin (c.right+1)) × (Aut X × Λ)

def paths (h : CoreFamily ht e p R c w C n Λ) (hf : ∀ z : Λ, FitsCore R c z.val.1) :
    Paths X (trimmed ht e p R c w) (Record X c Λ) :=
  Paths.mixture (h.fixedCut hf) (flat _).nonneg (flat _).norm

theorem paths_loss : (h.paths hf).loss ≤ Fintype.card V * omitted R := by
  refine (Paths.mixture_loss (h.fixedCut hf) (flat _).nonneg (flat _).norm).trans_le ?_
  have ht' : 1 ≤ omitted R + ∑ z : Λ, h.weight z := by
    refine h.total.trans_eq (congrArg (omitted R + ·) ?_)
    exact (sum_attach Λ (fun z => Extraction.mass (cutLaw ht e p R c w).mass z.2)).symm
  have he (i : Fin (c.right+1)) : (h.fixedCut hf i).loss =
      Fintype.card V * (1 - ∑ z, h.weight z) :=
    Paths.orbit_loss (cut_stochastic ht e p R c w i) (fun z => (h.block z).pos.le) (h.upper hf i)
  simp only [he,← Finset.sum_mul,Law.norm,one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith only [ht']) (Nat.cast_nonneg _)

theorem paths_bill (f : Aut X → Λ → ℝ) :
    (h.paths hf).bill (fun z => f z.2.1 z.2.2) =
      Fintype.card V * exteriorMean ht e w Λ f := by
  refine (Paths.mixture_bill (h.fixedCut hf) (flat _).nonneg (flat _).norm (fun _ z => f z.1 z.2)).trans ?_
  have he (i : Fin (c.right+1)) : (h.fixedCut hf i).bill (fun z => f z.1 z.2) =
      Fintype.card V * exteriorMean ht e w Λ f :=
    Paths.orbit_bill (cut_stochastic ht e p R c w i) (fun z => (h.block z).pos.le)
      (h.upper hf i) (fun z => f z.1 z.2)
  simp only [he,← Finset.sum_mul,Law.norm,one_mul]

theorem fixed_ends {u v : V} {z : Record X c Λ} (hz : (h.paths hf).value u v z ≠ 0)
    (ho : o ∈ z.2.2.val.2) : z.2.1 • leftEnd ht e o = u ∧ z.2.1 • rightEnd ht e z.1 o = v := by
  have hh : (h.fixedCut hf z.1).value u v z.2 ≠ 0 := right_ne_zero_of_mul hz
  obtain ⟨hl,hr,_⟩ := Paths.orbit_ends _ _ _ hh
  obtain ⟨hl',hr'⟩ := h.endpoints hf z.1 z.2.2 ho
  rw [← hl',← hr']
  exact ⟨hl,hr⟩

end CoreFamily

end LinearCycles.Pieces
end
