module

public import LinearCycles.StationPool

/-! Dominating a rooted class test by a stationary test on the full set of positions after the first piece. The witness alone must be separated from the marks. -/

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
variable {f₁ : CutWord X p R c → ℝ}
variable (h : CoreClass ht e p R c w C n (i,j) A) (hf : FitsCore R c (i,j))

theorem FitsCore.inside (hf : FitsCore R c (i,j)) (p : Plan) :
    coreSlots p R i j ⊆ coreSlots p R 1 0 := by
  intro a ha
  obtain ⟨hh,he⟩ := mem_product.mp ha
  obtain ⟨hu,hv⟩ := mem_Ico.mp hh
  have hi : c.left+1 ≤ i := hf.1
  exact mem_product.mpr ⟨mem_Ico.mpr (by omega),he⟩

def recordedRoot (ht : VertexTransitive X) (e : V) (N : ℕ) (v : V)
    (B₀ : Finset (Place p × V)) (o : TransCut X p R c) :=
  withRoot ht e B₀ (fun m => m.1.1) (fun m => m.1.2) Prod.snd (Guards.spacing N) v
    (fun _ => coreSlots p R 1 0) o

omit [Fintype V] in
theorem recorded_unit (ht : VertexTransitive X) (e : V) (N : ℕ) (v : V)
    (B₀ : Finset (Place p × V)) (o : TransCut X p R c) :
    0 ≤ recordedRoot ht e N v B₀ o ∧ recordedRoot ht e N v B₀ o ≤ 1 :=
  withRoot_unit _ _ _ _ _ _ _ _ _ _

namespace CoreClass

def validRoot (h : CoreClass ht e p R c w C n (i,j) A) (N : ℕ) (g : Aut X) (v : V)
    (B₀ : Finset (Place p × V)) (o : CutWord X p R c) :=
  (guardSlots (h.sites N g) (rooted (h.sites N g) v N) o).valid (Guards.spacing N) B₀

def rootSum (h : CoreClass ht e p R c w C n (i,j) A) (N D₂ : ℕ) (g : Aut X) (v : V)
    (B₀ : Finset (Place p × V)) (f : CutWord X p R c → ℝ) :=
  ∑ o, if h.validRoot N g v B₀ o then (h.sites N g).start N D₂ o * f o else 0

theorem sum_price (hn : ∀ o, 0 ≤ f₁ o) :
    ∑ o, (rootedPrices (h.sites N g) (rooted (h.sites N g) v N) N D₂ hn o).value B₀ =
      h.rootSum N D₂ g v B₀ f₁ := by
  refine sum_congr rfl fun o _ => ?_
  by_cases ha : h.validRoot N g v B₀ o <;> simp only [validRoot] at ha <;>
    simp [rootedPrices,beginPrices,Prices.initial,validRoot,ha]

theorem root_compare (hn : ∀ z, 0 ≤ G₀ z)
    (hh : ∀ o, h.validRoot N g v B₀ o → f₁ o ≤ G₀ (g,o)) :
    h.rootSum N D₂ g v B₀ f₁ ≤ classMean (cutLaw ht e p R c w) A (fun o => G₀ (g,o)) := by
  rw [← classLaw_mean _ _ h.pos]
  refine sum_le_sum fun o _ => ?_
  change (if h.validRoot N g v B₀ o then (h.sites N g).start N D₂ o * f₁ o else 0) ≤
    (h.sites N g).law.mass o * G₀ (g,o)
  split
  next ha =>
    exact (mul_le_mul_of_nonneg_left (hh o ha) ((h.sites N g).start_le _ _ o).1).trans
      (mul_le_mul_of_nonneg_right ((h.sites N g).start_le _ _ o).2 (hn _))
  exact mul_nonneg ((h.sites N g).law.nonneg _) (hn _)

include hf in
theorem record_witness (ha : h.validRoot N g v B₀ o) :
    throughSite (coreSlots p R i j) (coreMap ht e g o) v ≤ recordedRoot ht e N v B₀ (g,o) := by
  unfold throughSite
  split
  next he =>
    have hv := witness_at (F := h.sites N g) (v := v) (o := o) he
    have hh : separatedRoot ht e B₀ (fun m => m.1.1) (Guards.spacing N) v
        (fun _ => coreSlots p R 1 0) (g,o) :=
      ⟨_,hf.inside p hv.1,hv.2,witness_apart ha⟩
    rw [recordedRoot,withRoot,ite_eq_left hh]
    exact (h.assignment_eq ha).symm.le
  exact (recorded_unit _ _ _ _ _ _).1

end CoreClass

end LinearCycles.Pieces
end
