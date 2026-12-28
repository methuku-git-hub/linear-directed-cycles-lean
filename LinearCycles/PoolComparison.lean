module

public import LinearCycles.RootComparison

/-! Three comparisons for the stationary average. One marked test dominates every restricted exponential test. At level zero use either the pair indicator or the full exponential moment. -/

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

omit [Fintype V] in
theorem FitsCore.through (hf : FitsCore R c (i,j)) (p : Plan) (z : Place p → V) (v : V) :
    throughSite (coreSlots p R i j) z v ≤ throughSite (coreSlots p R 1 0) z v := by
  unfold throughSite
  split
  next he =>
    obtain ⟨a,ha,hv⟩ := he
    rw [ite_eq_left (show ∃ a ∈ coreSlots p R 1 0, z a = v from ⟨a,hf.inside p ha,hv⟩)]
  split <;> norm_num

theorem gain_le (hf : FitsCore R c (i,j)) (ht' : 0 ≤ t) (o : CutWord X p R c) :
    gain ht e w g i j ω t U' z' o ≤ gain ht e w g 1 0 ω t U' z' o := by
  rw [gain,gain,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (hf.inside p)
    fun _ _ _ => softHits_nn _ _ _ _ _) (by positivity)

def wholeBonus (ht : VertexTransitive X) (e : V) (w : Edge X → ℝ) (ω t : ℝ)
    (U : Finset I') (z : I' → V) (y : TransCut X p R c) :=
  gain ht e w y.1 1 0 ω t U z y.2

def wholeVisit (ht : VertexTransitive X) (e : V) (v : V) (y : TransCut X p R c) :=
  throughSite (coreSlots p R 1 0) (stationSlots ht e y) v

namespace CoreClass
include hf

theorem marked_above (ht' : 0 ≤ t)
    (hh : ∀ o, f₁ o ≤ throughSite (coreSlots p R i j) (coreMap ht e g o) v *
      gain ht e w g i j ω t U' z' o) :
    h.rootSum N D₂ g v B₀ f₁ ≤ classMean (cutLaw ht e p R c w) A (fun o =>
      recordedRoot ht e N v B₀ (g,o) * wholeBonus ht e w ω t U' z' (g,o)) := by
  refine h.root_compare (G₀ := fun y => recordedRoot ht e N v B₀ y *
    wholeBonus ht e w ω t U' z' y) (fun y => mul_nonneg (recorded_unit _ _ _ _ _ y).1
      (exp_pos _).le) (fun o ha => (hh o).trans ?_)
  exact mul_le_mul (h.record_witness hf ha) (gain_le hf ht' o) (exp_pos _).le
    (recorded_unit _ _ _ _ _ _).1

theorem pair_above
    (hh : ∀ o, f₁ o ≤ throughSite (coreSlots p R i j) (coreMap ht e g o) v *
      throughSite (coreSlots p R i j) (coreMap ht e g o) v') :
    h.rootSum N D₂ g v B₀ f₁ ≤ classMean (cutLaw ht e p R c w) A (fun o =>
      wholeVisit ht e v (g,o) * wholeVisit ht e v' (g,o)) := by
  refine h.root_compare (G₀ := fun y => wholeVisit ht e v y * wholeVisit ht e v' y)
    (fun y => mul_nonneg (throughSite_unit _ _ _).1 (throughSite_unit _ _ _).1)
    (fun o _ => (hh o).trans ?_)
  exact mul_le_mul (hf.through _ _ _) (hf.through _ _ _) (throughSite_unit _ _ _).1
    (throughSite_unit _ _ _).1

end CoreClass

end LinearCycles.Pieces
end
