module

public import LinearCycles.TurnIncidence
public import LinearCycles.ArcZone

/-! The combined deletion weights have rank at most twice the product parameter plus four and use only arc choices and internal turn seeds. Their expected incidence is bounded by the prescribed sampling budget. -/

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
variable (ha : ArcBudget s.size) (htau : τ ≤ 1/10^40)

abbrev ArcRules (X : Digraph V) (A : Type) := Rules (Arc V) (Outcome X A)

def ties : ArcRules X s.turn.Ω where
  Id := Fin 2 → Arc V
  uses := footprint (fun i => {i})
  fee := G.collision c
  nn t x := Allocation.product_nn (fun i => {i}) (n := 1) (y := fun i v => flags (G.flagged c) i v x)
    (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1/10)
    (fun i v => flags_nn _ _ _ x) t

def failures : ArcRules X s.turn.Ω where
  Id := Turn V
  uses := ends
  fee := G.failureCost
  nn q x := div_nonneg (broken_nn _ _ _ q x) (by unfold degreeScale; positivity)

def contacts : ArcRules X s.turn.Ω where
  Id := Fin 2 → Turn V
  uses := footprint ends
  fee := G.contact c
  nn t x := by
    have := zero_lt_one.trans_le G.scales.one
    have hd : 0 < degreeScale s.size := by rw [← G.scales.degree]; exact G.normalized
    exact Allocation.product_nn ends (n := 1) (y := fun i v => G.allFees c i v x)
      (by norm_num : (0 : ℝ) < 4) (by unfold pairCap; positivity : 0 < pairCap s.size)
      (fun i v => full_nn hd c.nn i v x) t

def products (D₂ n : ℕ) : ArcRules X s.turn.Ω where
  Id := Fin (n+1) → Turn V
  uses := footprint ends
  fee := G.tupleFee c D₂ n
  nn t x := by
    have := zero_lt_one.trans_le G.scales.one
    exact Allocation.product_nn ends (n := n) (y := fun i v => G.fees c i v x)
      (by unfold minimumFee Sites.cutoff degreeScale; positivity : 0 < minimumFee s.size D₂)
      (by unfold residualCap; positivity : 0 < residualCap s.size) (fun i v => G.fees_nn c i v x) t

def rules (D₂ n : ℕ) : ArcRules X s.turn.Ω :=
  ((G.ties c).plus G.failures).plus ((G.contacts c).plus (G.products c D₂ n))

theorem rules_rank (D₂ n : ℕ) : (G.rules c D₂ n).rank (2*n+4) := by
  refine Rules.plus_rank _ _ (Rules.plus_rank _ _ ?_ ?_) (Rules.plus_rank _ _ ?_ ?_)
  · intro t
    exact (tuple_size (fun i => {i}) (fun _ => (card_singleton _).le) t).trans (by omega)
  · intro q
    exact (end_rank q).trans (by omega)
  · intro t
    exact (tuple_size ends end_rank t).trans (by omega)
  intro t
  exact (tuple_size ends end_rank t).trans (by omega)

theorem rules_read (D₂ n : ℕ) : (G.rules c D₂ n).reads zone := by
  refine Rules.plus_reads _ _ (Rules.plus_reads _ _ ?_ ?_) (Rules.plus_reads _ _ ?_ ?_)
  · intro t
    exact local_product one_zone (flags_dep (G.flagged c)) t
  · intro q x y he
    exact congrArg (· / (degreeScale s.size/10^28))
      (broken_dep G.Z G.weight G.T q x y (fun i hi => he i (turn_zone q hi)))
  · intro t
    exact local_product turn_zone (fun q v => full_dep q v) t
  intro t
  exact local_product turn_zone (G.fees_dep c) t

include hr hg hs ha htau in
theorem rules_budget (b : Arc V) :
    (G.rules c D₂ n).expected G.law b ≤ G.frequency b/10^5 := by
  rw [rules,Rules.plus_expected,Rules.plus_expected,Rules.plus_expected]
  have h₁ : (G.ties c).expected G.law b ≤ G.frequency b/10^7 := G.collision_risk hg hr c ha b
  have h₂ : G.failures.expected G.law b ≤ G.frequency b/10^7 := G.failure_risk htau b
  have h₃ : (G.contacts c).expected G.law b ≤ G.frequency b/10^7 := G.contact_risk hg hr c ha b
  have h₄ : (G.products c D₂ n).expected G.law b ≤ G.frequency b/10^7 := G.tuple_risk hg hr c hs b
  linarith only [h₁,h₂,h₃,h₄,G.freq_nn b]

end Network
end Selection

end LinearCycles.Pieces
end
