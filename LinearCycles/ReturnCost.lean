module

public import LinearCycles.ReturnCensus
public import LinearCycles.WeightedAlternative

/-! The comparison cost for all ordered returns is exponentially small up to a fixed power of the scale. -/

@[expose] public section
noncomputable section
namespace LinearCycles.Pieces
open DirectedCycles Finset Kernel Subdivision Intervals
open scoped Classical

variable {V T : Type} [Fintype V] [Fintype T] {X : Digraph V} {e : V} {q : Edge X → ℝ} {r : ℕ}

open Geometry Real Model Restriction Sampling Tests
variable {ht : VertexTransitive X} {α ε : ℝ} {C B u R : ℕ}
namespace Selection
variable (s : Selection ht e α ε C B u)
variable {s} {v v' : V}
open Guards Cuts Extraction Encounters Sampling.Returns

variable {γ γ₀ : ℝ} {D₂ F₀ : ℕ} {A : Type} [Fintype A] {K : Kernel V}

theorem fixed_payment (P : Paths X K A) (a : A → s.Constituent) (v : V)
    (h : (Itinerary.single P a).bill (fun z => z.price D₂ v) ≤ partCap s.size) :
    P.bill (fun z => fixedHit v (a z)) ≤ (s.size:ℝ)^2 := by
  rw [Itinerary.single_bill] at h
  refine le_trans ?_ (h.trans ?_)
  · refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => restrict_measure P (fun z _ => ?_)
    unfold fixedHit
    split
    next hh => exact (a z).price_cover D₂ v hh
    exact (a z).price_nn D₂ v
  have hn : (1:ℝ) ≤ s.size := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) s.size_two)
  rw [partCap,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

variable (hs : s.Setup γ γ₀ D₂ F₀)
include hs

theorem tail_census (v : V) :
    Limited s.drawTail (s.census v) ((s.size:ℝ)^2) (returnFactor α C s.size) := by
  let P := tailPaths ht e s.p s.w s.tail_pos
  refine single_bound P Constituent.tail (s.census v) ?_
  exact brief_bound P (fun z => fixedHit_nn v (.tail z))
    (fixed_payment (D₂ := D₂) P Constituent.tail v ((partPrices hs.ready hs.stamps).tail_mean v))
    (mul_nonneg (sq_nonneg _) (exp_pos _).le)

theorem short_census (v : V) (i : s.Length) (h : ¬s.long (len i.val)) :
    Limited (s.shortStep i h) (s.census v) ((s.size:ℝ)^2) (returnFactor α C s.size) := by
  let P := wholePaths ht e s.p s.w (len i.val) (cutWindow B (len i.val))
  refine single_bound P (.short i h) (s.census v) ?_
  exact brief_bound P (fun z => fixedHit_nn v (.short i h z))
    (fixed_payment (D₂ := D₂) P (.short i h) v ((partPrices hs.ready hs.stamps).short_mean v i h))
    (mul_nonneg (sq_nonneg _) (exp_pos _).le)

variable (hN : spreadConstant u (u^60) C α ≤ s.size) (hn : 4 ≤ (s.size:ℝ))
include hN hn

theorem paired_census (v : V) :
    Limited (s.turn.append s.turn) (s.census v) ((s.size:ℝ)^191) (returnFactor α C s.size) := by
  refine double_turn s.chosen s.drawCut (t := s.drawTail) (p := s.census v) hn
    (δ := returnFactor α C s.size) (exp_pos _).le ?_ (tail_census hs v)
  intro i
  unfold drawCut
  split
  next h => exact long_census hN v i h
  next h => exact short_census hs v i h

def returnCost (s : Selection ht e α ε C B u) (a b : s.turn.Ω) :=
  ∑ v, costAt s.turn (s.census v) a b

omit hs hN hn in
theorem returnCost_nn (s : Selection ht e α ε C B u) (a b : s.turn.Ω) : 0 ≤ s.returnCost a b :=
  sum_nonneg fun _ _ => Counts.cost_nn _

theorem comparison_returns :
    Network.comparisonCost (s := s) s.returnCost ≤
      Fintype.card V * ((s.size:ℝ)^191 * returnFactor α C s.size) :=
  paired_bound (s := s.turn) (f := s.census) (paired_census hs hN hn)

end Selection

end LinearCycles.Pieces
end
