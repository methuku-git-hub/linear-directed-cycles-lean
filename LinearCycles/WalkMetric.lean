module

public import LinearCycles.ExtremeSlots
public import LinearCycles.StationarySlots

/-! The metric built from actual slot laws at all positive lengths up to N.
The prefactor on each direction is one over four times the squared slot count. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry
variable (ht : VertexTransitive X) (e : V) (r N : ℕ) (P : Law T)

abbrev Pair (r : ℕ) := Fin (r+3) × Fin (r+3)

def first (e : V) (r : ℕ) (i : Pair r) : List (Letter X T) → V :=
  initial e r i.1.val

def last (i : Pair r) : List (Letter X T) → V := finalAt ht e r i.2.val

def sampled (q : Edge X → ℝ) (i : Slots N (r+3)) : Kernel V :=
  stationary X (raw (draw ht e r q P) (gap i))
    (fun z => first e r i.2 (List.ofFn z)) (fun z => last ht e r i.2 (List.ofFn z))

def metricEdges (q : Edge X → ℝ) :=
  edge price (sampled ht e r N P q)

theorem sampled_st (q : Edge X → ℝ) (i : Slots N (r+3)) :
    Stochastic X (sampled ht e r N P q i) := stationary_st ht _ _ _

theorem metric_light (q : Edge X → ℝ) : Light (metricEdges ht e r N P q) :=
  edge_light (price_cheap N (r+3) (by omega)) (sampled_st ht e r N P q)

theorem metric_inv (q : Edge X → ℝ) : Sym X (best (metricEdges ht e r N P q)) :=
  best_invariant (price_cheap N (r+3) (by omega)) (sampled_st ht e r N P q)

theorem metric_volume (q : Edge X → ℝ) (v : V) (t : ℝ) :
    ((near (metricEdges ht e r N P q) v t).card:ℝ) ≤ 2 * Real.exp t :=
  near_size (price_cheap N (r+3) (by omega)) (sampled_st ht e r N P q) v t

theorem metric_continuous (v z : V) :
    ContinuousOn (fun q => best (metricEdges ht e r N P q) v z) (domain (Edge X)) := by
  apply continuous_slots (price_cheap N (r+3) (by omega)) (fun w _ => sampled_st ht e r N P w)
  intro i a b
  apply stationary_continuous
  intro x
  exact continuousOn_finsetProd univ fun j _ => draw_continuous ht e r P (x j)

end LinearCycles.Pieces
end
