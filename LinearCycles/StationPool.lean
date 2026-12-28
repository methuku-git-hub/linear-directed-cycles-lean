module

public import LinearCycles.CoreStrong

/-! Averaging exterior classes at their original probabilities. Each retained list can be charged against a single stationary terminal word at its translate. -/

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
variable {Λ : Finset ((ℕ × ℕ) × Finset (CutWord X p R c))}
variable {C₀ : Aut X → Λ → ℝ} {G₀ : TransCut X p R c → ℝ}

def exteriorMean (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ)
    (Λ : Finset ((ℕ × ℕ) × Finset (CutWord X p R c))) (C₀ : Aut X → Λ → ℝ) :=
  (flat (Aut X)).mean fun g =>
    ∑ z : Λ, Extraction.mass (cutLaw ht e p R c w).mass z.val.2 * C₀ g z

namespace CoreFamily
variable (h : CoreFamily ht e p R c w C n Λ)

include h in
theorem block (z : Λ) : CoreClass ht e p R c w C n (z.val.1.1,z.val.1.2) z.val.2 :=
  (h.data _ z.property).2

include h
theorem pool (hn : ∀ y, 0 ≤ G₀ y)
    (he : ∀ g z, C₀ g z ≤ classMean (cutLaw ht e p R c w) z.val.2 (fun o => G₀ (g,o))) :
    exteriorMean ht e w Λ C₀ ≤ (stationLaw ht e p R c w).mean G₀ := by
  rw [stationLaw,translate_mean]
  refine Law.mono _ fun g => ?_
  let P := cutLaw ht e p R c w
  let f := fun o => P.mass o * G₀ (g,o)
  have hp : Set.PairwiseDisjoint (Λ : Set ((ℕ × ℕ) × Finset (CutWord X p R c))) Prod.snd :=
    fun z hz y hy => h.disjoint z hz y hy
  have hu : ∑ z : Λ, ∑ o ∈ z.val.2, f o ≤ P.mean (fun o => G₀ (g,o)) := by
    have hh : ∑ z : Λ, ∑ o ∈ z.val.2, f o = ∑ z ∈ Λ, ∑ o ∈ z.2, f o :=
      sum_attach Λ (fun z => ∑ o ∈ z.2, f o)
    rw [hh,← sum_biUnion hp]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun o _ _ => mul_nonneg (P.nonneg _) (hn _))
  refine le_trans (sum_le_sum fun z _ => ?_) hu
  have hpos := (h.block z).pos
  refine (mul_le_mul_of_nonneg_left (he g z) hpos.le).trans_eq ?_
  rw [classMean,mul_div_cancel₀ _ hpos.ne']

end CoreFamily

end LinearCycles.Pieces
end
