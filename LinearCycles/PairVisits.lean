module

public import LinearCycles.PairOrders

/-! Visits count every position. Express the product of the two counts as a sum over translated pairs before estimating it. -/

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

def siteVisits (U : Finset I) (z : I → V) (v : V) := ∑ a ∈ U, atVertex v (z a)

omit [Fintype V] in
theorem siteVisits_nn (U : Finset I) (z : I → V) (v : V) : 0 ≤ siteVisits U z v :=
  sum_nonneg fun _ _ => (atVertex_unit _ _).1

omit [Fintype V] in
theorem siteVisits_mono {U U' : Finset I} (h : U ⊆ U') (z : I → V) (v : V) :
    siteVisits U z v ≤ siteVisits U' z v :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => (atVertex_unit _ _).1

theorem allPairs_mean (ht : VertexTransitive X) (e : V) (v z : V) (o : CutWord X p R c) :
    Fintype.card V * (flat (Aut X)).mean (fun g =>
      siteVisits (coreSlots p R 1 0) (coreMap ht e g o) v *
      siteVisits (coreSlots p R 1 0) (coreMap ht e g o) z) = allPairs ht e p v z o := by
  unfold siteVisits allPairs
  simp only [Finset.sum_mul,Finset.mul_sum,Law.sum,coreMap,slotMap,recording,one_smul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  exact (orbit_product X _ _ _ _).symm

theorem station_pairs (ht : VertexTransitive X) (e : V) (p : Plan) (w : Edge X → ℝ)
    (R : ℕ) (c : Window) (v z : V) :
    Fintype.card V * (stationLaw ht e p R c w).mean (fun o =>
      siteVisits (coreSlots p R 1 0) (stationSlots ht e o) v *
      siteVisits (coreSlots p R 1 0) (stationSlots ht e o) z) =
      (cutLaw ht e p R c w).mean (allPairs ht e p v z) := by
  let H := fun g (o : CutWord X p R c) =>
    siteVisits (coreSlots p R 1 0) (coreMap ht e g o) v *
    siteVisits (coreSlots p R 1 0) (coreMap ht e g o) z
  rw [stationLaw,translate_mean]
  change Fintype.card V * (flat (Aut X)).mean (fun g => (cutLaw ht e p R c w).mean (H g)) = _
  rw [exchange (flat (Aut X)) _ H,← Law.scale]
  exact Law.congr _ fun o _ => allPairs_mean ht e v z o

def spreadConstant (u r C : ℕ) (α : ℝ) :=
  ((r+3:ℕ):ℝ)^2 * 2 * trianglePrice u r C α

theorem spreadConstant_pos (u r C : ℕ) (ha : 0 < α) : 0 < spreadConstant u r C α := by
  have hh := decayCost_pos (spreadRate_pos ha C)
  unfold spreadConstant trianglePrice spreadFactor localFactor pairScale
  positivity

theorem Selected.pair_visits (s : Selected ht e p α ε H C u L b₀ w R) (hc : c.fits R)
    (ht' : 0 ≤ t) (hd : best (walkMetric ht e p w) v v' ≤ exp (-t)) :
    Fintype.card V * (stationLaw ht e p R c w).mean (fun o =>
      siteVisits (coreSlots p R 1 0) (stationSlots ht e o) v *
      siteVisits (coreSlots p R 1 0) (stationSlots ht e o) v') ≤
      spreadConstant u p.radius C α * R * exp (-(spreadRate α C * t)) := by
  rw [station_pairs]
  rw [show allPairs ht e p v v' (R := R) (c := c) = _ from funext (allPairs_eq ht e v v')]
  rw [Law.sum]
  refine le_trans (b := ∑ _ : Fin (p.radius+3), ∑ _ : Fin (p.radius+3),
    2*((R:ℝ)*trianglePrice u p.radius C α * exp (-(spreadRate α C * t)))) ?_ ?_
  · refine sum_le_sum fun a _ => ?_
    rw [Law.sum]
    exact sum_le_sum fun b _ => s.both_orders hc (a,b) ht' hd
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,spreadConstant]
  exact le_of_eq (by ring)

end LinearCycles.Pieces
end
