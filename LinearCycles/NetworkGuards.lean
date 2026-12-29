module

public import LinearCycles.ArcExperiment
public import LinearCycles.OfferExperiment
public import LinearCycles.ReserveRates
public import LinearCycles.OfferPolicy
public import LinearCycles.ExperimentOrder

/-! Set the two reservation laws on the sampled network, using a turn cost that covers every marked site and a residual bound after deletions. -/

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

structure Costs (s : Selection ht e α ε C B u) where
  F : s.turn.Ω → V → ℝ
  H : s.turn.Ω → Finset V
  nn : ∀ z v, 0 ≤ F z v
  covers : ∀ z v, v ∈ H z → 1 ≤ F z v
  size : ∀ z, ((H z).card:ℝ) ≤ markCap s.size
  total : ∀ z, ∑ v, F z v ≤ turnCap s.size
  mean : ∀ v, s.turn.paths.bill (fun z => F z v) ≤ turnCap s.size

variable {s}
namespace Network
variable (G : s.Network γ γ₀ τ ξ) (hg : γ₀ ≤ 1) (a : ReserveScale s.size)
variable (c : s.Costs) {ι : Type} [Fintype ι]
  (out : Turn V → Option s.turn.Ω) (allow : ι → Finset (Turn V))
  (ha : ∀ i, (allow i).card ≤ 10^10) (hc : ∀ q, (univ.filter (fun i => q ∈ allow i)).card ≤ 10^10)

def firstGuard : Experiment G.law V (firstRate s.size) (1/10) s.size :=
  arcExperiment s.turn.paths G.frame G.rates G.exclude G.at_least
    (by unfold turnCap; positivity : 0 ≤ turnCap s.size)
    (by have := a.pos; unfold watchCut; positivity : 0 < watchCut s.size)
    c.nn c.total a.card_le (fun v => a.arc_site hg (c.mean v) G.scales.pos.le)
    (fun b => a.rare_arc (G.rare_rates.cap b)) (by unfold firstRate; positivity)
    (by norm_num) (by norm_num)

def Residual (c : s.Costs) (S : Finset V) (out : Turn V → Option s.turn.Ω) :=
  ∀ v ∉ S, (∑ q, Paths.extend (fun z => c.F z v) (out q)) / degreeScale s.size ≤ residualCap s.size

def secondGuard (S : Finset V) (hs : Residual c S out) :
    Experiment (G.offerLaw ι) V (siteLimit s.size) (1/10) s.size :=
  offerExperiment out allow c.H S G.offer_ratio c.F c.nn c.covers ha hc c.size
    (by unfold markCap; positivity) a.offer (by rw [G.scales.degree]; exact hs)
    G.normalized (lt_of_lt_of_le zero_lt_one G.scales.offers.1)
    (by unfold residualCap; positivity : 0 ≤ residualCap s.size)
    a.second (a.rare_offer G.scales) (by norm_num)

end Network
end Selection

end LinearCycles.Pieces
end
