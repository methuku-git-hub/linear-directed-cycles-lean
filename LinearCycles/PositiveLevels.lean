module

public import LinearCycles.MarkScale

/-! Initial positive levels for individual cores and stationary roots with the overlap exponential and the full scaling factor. -/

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

variable (s : Selected ht e p α ε H C u L b₀ w R)
    (ht' : MomentRate α B ω u C t) (hv : LinearVisits (walkMetric ht e p w) U' z' B)
    (hs : MarkScale α p.radius u C F₀ N) (hd : deepWidth N ≤ D) (hsep : Apart U₀ pos D)
    (hl : 1 ≤ U₀.card)
include s ht' hv hs hd hsep hl

theorem CoreClass.positive_level (h : CoreClass ht e p R c w C n (i,j) A)
    (hf : FitsCore R c (i,j)) (slotNo : I → Fin (p.radius+3)) (label : I → V) (g : Aut X)
    (hp : ∀ a ∈ U₀, i+D ≤ pos a ∧ pos a+1+D ≤ R-j) :
    markFactor N F₀^U₀.card * classMean (cutLaw ht e p R c w) A
      (fun o => classMarks ht e U₀ pos slotNo label g o *
        exp (t/2 * overlapSum (walkMetric ht e p w) ω U' z' (coreSlots p R i j)
          (coreMap ht e g o))) ≤ ((N:ℝ)^(10*F₀))⁻¹ := by
  have hn : (14:ℝ) ≤ N := by exact_mod_cast (by have := hs.large; omega : 14 ≤ N)
  have hx := hn.trans (le_self_pow₀ hs.one (by omega : C+3 ≠ 0))
  exact hs.scaled hl ((h.mixed_marks s ht' hv hf slotNo label g
    (by have := hs.width; omega) hsep hp hs.gain.1 (hs.price D hd)).trans
    (mul_le_mul_of_nonneg_right hx (pow_nonneg hs.gain.1.le _)))

theorem Selected.rooted_level (hc : c.left < R) (hr : 4*(p.radius+3)^2 ≤ R)
    (hr' : R ≤ N) (v : V) (hy : ∀ o, Y o ⊆ coreSlots p R 1 0)
    (slotNo : I → Fin (p.radius+3)) (label : I → V) (hp : ∀ a ∈ U₀, pos a < R) :
    markFactor N F₀^U₀.card * (Fintype.card V * (stationLaw ht e p R c w).mean (fun o =>
      withRoot ht e U₀ pos slotNo label D v Y o *
        exp (t/2 * overlapSum (walkMetric ht e p w) ω U' z' (Y o) (stationSlots ht e o)))) ≤
      ((N:ℝ)^(10*F₀))⁻¹ := by
  have hq := (hs.price D hd).trans (pow_le_pow_of_le_one hs.gain.1.le hs.gain.2
    (by decide : (2:ℕ) ≤ 4))
  exact hs.scaled hl ((s.stationary_mixed ht' hv hc hr v hy slotNo label (hs.width.trans hd)
    hsep hp hs.gain.1 hq).trans (mul_le_mul_of_nonneg_right (hs.root hr') (pow_nonneg hs.gain.1.le _)))

end LinearCycles.Pieces
end
