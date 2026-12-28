module

public import LinearCycles.ForwardMoment
public import LinearCycles.CutPrice

/-! Explicit sufficient inequalities for smoothing, independent of the graph or of the chosen law. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Model Real Restriction
variable {α ε : ℝ} {H b C u L i : ℕ} {p : Plan} {ht : VertexTransitive X}
variable {R : ℕ}
open Filter Topology
variable {w : Edge X → ℝ} {x : List (Letters X p)} {n : ℕ}
variable {j l : ℕ} {z : Fin R → Letters X p} {c d : ℝ}
open Cuts
variable {a : Window}
open Info
variable {k m t : ℕ}
open Tests
variable {f : ℕ → Observation V → ℝ}

structure SmoothWindow (a : Window) (α ε : ℝ) (C R t : ℕ) : Prop where
  fits : a.fits R
  pos : 0 < t
  steps : t ≤ a.left
  cost : score α t + baseCost C R t ε + baseCost C R t ε +
    2*(1+log R) + a.incline*t ≤ 1/10^21 * t
  depth : (t:ℝ) ≤ a.depth
  mass : 2 * jump a (ratioLimit R C) * (10^21 * a.depth) ≤ net a (ratioLimit R C)
  shift : t*jump a (ratioLimit R C) ≤ 1/10^10 * a.depth

theorem translated_Z :
    Z (baseLaw ht e p R w) (scores (energy ht e p R a w) a.incline) a.left a.depth =
      normalizer ht e p R a w :=
  second_avg (flat (Aut X)) ((model ht e p w).terminalLaw R)
    (fun z => Cuts.mass (scores (level ht e p R a w) a.incline z) a.left a.depth)

theorem cost_nonneg (hr : 0 < R) (hα : 0 ≤ α) (he : 0 ≤ ε) :
    0 ≤ score α t + baseCost C R t ε + baseCost C R t ε := by
  have hh := log_nonneg (show (1:ℝ) ≤ R by exact_mod_cast hr)
  have hc := log_nonneg (by norm_num : (1:ℝ) ≤ 32)
  unfold score baseCost
  positivity

theorem prob_translated (Q : Law T) (F : T → Prop) :
    (translated X Q).prob (fun z => F z.2) = Q.prob F :=
  second_avg (flat (Aut X)) Q (fun z => if F z then 1 else 0)

variable (s : Selected ht e p α ε H C u L b w R) (h : SmoothWindow a α ε C R t)
include s h

theorem Selected.cut_budget :
    let Y := scores (energy ht e p R a w) a.incline
    let Z' := Z (baseLaw ht e p R w) Y a.left a.depth
    Pieces.score α t + baseCost C R t ε + baseCost C R t ε +
      2*(1+log ((a.left+1:ℝ)/Z')) + a.incline*t ≤ 1/10^21 * t ∧
    a.depth ≤ 1/10^21 * Z' ∧ (t:ℝ) ≤ 1/10^10 * Z' := by
  let P := baseLaw ht e p R w
  let Y := scores (energy ht e p R a w) a.incline
  let N := Z P Y a.left a.depth
  have hn : 1 ≤ N := normalizer_ge P Y _ _
  have he : 10^21 * a.depth ≤ N := by
    unfold N P Y
    rw [translated_Z]
    exact le_of_mul_le_mul_left (h.mass.trans (s.normalizer_lb h.fits))
      (mul_pos (by norm_num) (jump_pos a C s.pos))
  refine ⟨?_,by change a.depth ≤ 1/10^21*N; linarith,?_⟩
  · have hr : (a.left:ℝ)+1 ≤ R := by
      have hf := h.fits
      unfold Window.fits at hf
      exact_mod_cast (by omega : a.left+1 ≤ R)
    have hx : 0 < N := by linarith
    have hh := log_le_log (by positivity : 0 < (a.left+1:ℝ)/N)
      ((div_le_self (by positivity) hn).trans hr)
    exact le_trans (by unfold N P Y at hh; linarith only [hh]) h.cost
  change (t:ℝ) ≤ 1/10^10 * N
  linarith [h.depth]

theorem Selected.cut_error :
    let Y := scores (energy ht e p R a w) a.incline
    let J := ratioLimit R C
    a.left * (baseLaw ht e p R w).prob
      (fun z => ¬good Y a.left (jump a J) (net a J) z) ≤ 1 := by
  let Y := scores (level ht e p R a w) a.incline
  let J := ratioLimit R C
  let Q := (model ht e p w).terminalLaw R
  have he := prob_translated (X := X) Q (fun z => ¬good Y a.left (jump a J) (net a J) z)
  exact (congrArg ((a.left:ℝ) * ·) he).trans_le (s.bad_cost h.fits).1

end LinearCycles.Pieces
end
