module

public import LinearCycles.NetworkLoad
public import LinearCycles.ResidualMean
public import LinearCycles.ProductScale

/-! Charge the ordered product tests on the actual filtered turn weights. The incidence at an arc is at most its sampling probability divided by ten million. -/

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
open Prune Tour
variable {γ γ₀ τ ξ : ℝ}
open Guards
variable {d D₂ F₀ : ℕ} {v v' : V} {b : ℝ}
variable {s} (a : s.Ready D₂ F₀) (h : StampScale s.p.radius s.size)
namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1) (hr : ReserveScale s.size)
  (c : s.Costs)
open Allocation
variable {n : ℕ} {x : Draw X s.turn.Ω} {A : Finset (Arc V)}
variable (hs : ProductScale s.size D₂ n)

def frequency (b : Arc V) := activity (arcRate γ₀ s.size) (Tests.joint G.T G.Z e) b

theorem freq_nn (b : Arc V) : 0 ≤ G.frequency b :=
  mul_nonneg (mul_nonneg (by norm_num) G.scales.positive.le)
    (sum_nonneg fun _ _ => G.rates.nn _ _)

def fees := thin G.Z G.weight G.T c.F (degreeScale s.size) (G.flagged c)

theorem fees_nn (q : Turn V) (v : V) (x : Draw X s.turn.Ω) : 0 ≤ G.fees c q v x :=
  (thin_range (G.flagged c) (by unfold degreeScale; positivity :
    0 ≤ degreeScale s.size) c.nn q v x).1

theorem fees_dep (q : Turn V) (v : V) : Law.Depends (coordinates q) (G.fees c q v) :=
  thin_dep _ _ _ _ _ _ _ _

theorem fees_total (b : Arc V) :
    ∑ v, through ends (fun q => (Law.independent G.law).mean (G.fees c q v)) b ≤
      G.frequency b * (20*turnCap s.size) := by
  unfold fees
  rw [← G.scales.degree]
  exact thin_total s.turn.paths (G.flagged c) G.frame G.rates G.weight G.at_least
    (by unfold turnCap; positivity) c.nn c.total b

include hg hr in
theorem fees_site (v : V) :
    ∑ q, (Law.independent G.law).mean (G.fees c q v) ≤ rawCap s.size := by
  have hp : 0 < degreeScale s.size := by rw [← G.scales.degree]; exact G.normalized
  exact (thin_site s.turn.paths G.rates (G.flagged c) hp c.nn v).trans (G.site_cost hg hr c v)

def tupleFee (D₂ n : ℕ) :=
  productTest ends (G.fees c) n (minimumFee s.size D₂) (residualCap s.size)

include hg hr hs in
theorem tuple_risk (b : Arc V) :
    through (footprint ends)
      (fun t => (Law.independent G.law).mean (G.tupleFee c D₂ n t)) b ≤ G.frequency b/10^7 := by
  have hp := hs.positive
  refine le_trans ?_ (hs.inc (G.freq_nn b))
  exact product_risk ends G.law coordinates (G.fees c) (G.fees_dep c) coords_disjoint
    (by unfold minimumFee Sites.cutoff degreeScale; positivity)
    (by unfold residualCap; positivity)
    (by unfold rawCap; positivity)
    (G.fees_nn c) (G.fees_site hg hr c) (G.fees_total c b) n

theorem tuple_dep (D₂ : ℕ) (t : Fin (n+1) → Turn V) :
    Law.Depends (footprint coordinates t) (G.tupleFee c D₂ n t) :=
  product_dep ends coordinates (G.fees c) (G.fees_dep c) _ _ _

end Network
end Selection

end LinearCycles.Pieces
end
