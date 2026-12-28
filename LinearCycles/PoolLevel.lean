module

public import LinearCycles.PoolComparison

/-! Tests on one constituent averaged over all admissible exteriors and all translations. The zero-mark estimates retain the graph order in the denominator. -/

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
variable {f₀ : Aut X → Λ → CutWord X p R c → ℝ}
namespace CoreFamily
variable (h : CoreFamily ht e p R c w C n Λ) (hf : ∀ z : Λ, FitsCore R c z.val.1)
    (s : Selected ht e p α ε H C u L b₀ w R)

def rootMean (h : CoreFamily ht e p R c w C n Λ) (N D₂ : ℕ) (v : V)
    (B₀ : Finset (Place p × V)) (f : Aut X → Λ → CutWord X p R c → ℝ) :=
  exteriorMean ht e w Λ (fun g z => (h.block z).rootSum N D₂ g v B₀ (f g z))

include hf s
theorem pair_mean (hc : c.fits R) (ht' : 0 ≤ t)
    (hd : best (walkMetric ht e p w) v v' ≤ exp (-t))
    (hh : ∀ g z o, f₀ g z o ≤
      throughSite (coreSlots p R z.val.1.1 z.val.1.2) (coreMap ht e g o) v *
      throughSite (coreSlots p R z.val.1.1 z.val.1.2) (coreMap ht e g o) v') :
    h.rootMean N D₂ v B₀ f₀ ≤
      spreadConstant u (u^60) C α * ((R:ℝ) / Fintype.card V) * exp (-(spreadRate α C*t)) := by
  refine le_trans (h.pool (G₀ := fun y => wholeVisit ht e v y * wholeVisit ht e v' y)
    (fun _ => mul_nonneg (throughSite_unit _ _ _).1 (throughSite_unit _ _ _).1)
    (fun g z => (h.block z).pair_above (hf z) (hh g z))) ?_
  exact s.stationary_sites hc ht' hd (Y := fun _ => coreSlots p R 1 0) (fun _ => Subset.rfl)

variable (ht' : MomentRate α B ω u C t) (hv : LinearVisits (walkMetric ht e p w) U' z' B)
    (hh : ∀ g z o, f₀ g z o ≤
      throughSite (coreSlots p R z.val.1.1 z.val.1.2) (coreMap ht e g o) v *
      gain ht e w g z.val.1.1 z.val.1.2 ω t U' z' o)

omit s in
include ht' hh in
theorem marked_mean :
    h.rootMean N D₂ v B₀ f₀ ≤ (stationLaw ht e p R c w).mean (fun y =>
      recordedRoot ht e N v B₀ y * wholeBonus ht e w ω t U' z' y) :=
  h.pool (fun y => mul_nonneg (recorded_unit _ _ _ _ _ y).1 (exp_pos _).le)
    (fun g z => (h.block z).marked_above (hf z) ht'.pos.le (hh g z))

include ht' hv hh
theorem bonus_mean (hc : c.left < R) (hr : 4*(p.radius+3)^2 ≤ R) :
    h.rootMean N D₂ v ∅ f₀ ≤ (R:ℝ)^2 / Fintype.card V := by
  refine (h.marked_mean hf ht' hh).trans (le_trans ?_
    (s.stationary_moment ht' hv hc hr v (fun _ => coreSlots p R 1 0) (fun _ => Subset.rfl)))
  refine Law.mono _ fun y => ?_
  simp only [recordedRoot,withRoot,separatedRoot,awayFrom,notMem_empty,false_implies,
    implies_true,and_true,classMarks,markedAt,prod_empty,ite_mul,one_mul,zero_mul]
  split
  · rw [wholeBonus,gain,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith [ht'.pos] : t/2 ≤ t)
      (sum_nonneg fun _ _ => softHits_nn _ _ _ _ _)
  exact le_rfl

end CoreFamily

end LinearCycles.Pieces
end
