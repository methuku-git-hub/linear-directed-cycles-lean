module

public import LinearCycles.MatchedPairs
public import LinearCycles.DrawMoments

/-! A connected auxiliary tour with all the estimates for strong pairs on its eligible set. Every turn is equipped with its actual record from the first experiment. -/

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
open Filter Law
variable (G : s.Network γ γ₀ τ ξ) (hs : s.Setup γ γ₀ D₂ F₀)
open Encounters Staged
variable {J₀ : ℕ} {M ω t : ℝ} (hg : γ₀ ≤ 1) (ht' : MomentRate α M ω u C t)
    (he : Exponents J₀ d D₂ F₀)

structure PairedTour (hs : s.Setup γ γ₀ D₂ F₀) (hg : γ₀ ≤ 1) (ht' : MomentRate α M ω u C t)
    (d J₀ : ℕ) (c₀ : ℝ) where
  draws : G.CheckedDraws hs hg ht' d J₀
  choices : V → Fin (options s.size)
  pairs : draws.PairLimited choices c₀
  order : Fin (Fintype.card ↥draws.data.kept) ≃ ↥draws.data.kept
  continuous : ∀ i, start (order (finRotate _ i)).val = finish (order i).val
  available : ∀ i, Tests.pair ((order i).val,(order (finRotate _ i)).val) ∈ draws.data.eligible choices

include he in
theorem make_tour {c₀ : ℝ} (hc : 0 < c₀) (hd : densityCost u C α * γ₀ ≤ c₀)
    (m : G.CheckedDraws hs hg ht' d J₀) : Nonempty (G.PairedTour hs hg ht' d J₀ c₀) := by
  obtain ⟨j,hj⟩ := m.pair_choice he hc hd
  obtain ⟨f,hf⟩ := m.data.tour j
  exact ⟨⟨m,j,hj,f,fun i => (hf i).1,fun i => (hf i).2⟩⟩

namespace PairedTour
variable {G hs hg ht'} {c₀ : ℝ} (p : G.PairedTour hs hg ht' d J₀ c₀)

abbrev size := Fintype.card ↥p.draws.data.kept
abbrev slots := Fin p.size
def turn (i : p.slots) := Tests.pair ((p.order i).val,(p.order (finRotate _ i)).val)
abbrev eligible := p.draws.data.eligible p.choices

theorem bounds :
    arcRate γ₀ s.size * Nat.card V / 2 ≤ (p.size:ℝ) ∧
      (p.size:ℝ) ≤ 3*arcRate γ₀ s.size * Nat.card V := p.draws.data.size

theorem eligible_record (q : Turn V) (hq : q ∈ p.eligible) : ∃ z, p.draws.data.frozen q = some z :=
  p.draws.data.available_record (p.draws.data.index_allowed ((p.draws.data.indexed p.choices).mp hq))

def record (i : p.slots) := (p.eligible_record (p.turn i) (p.available i)).choose

theorem saved (i : p.slots) : p.draws.data.frozen (p.turn i) = some (p.record i) :=
  (p.eligible_record (p.turn i) (p.available i)).choose_spec

theorem original (i : p.slots) :
    Sampling.record G.Z G.weight G.T (p.turn i) p.draws.data.x = some (p.record i) :=
  G.saved _ _ _ _ (p.saved i)

theorem injective : Function.Injective p.turn :=
  fun _ _ hij => p.order.injective (Subtype.ext (Subtype.ext (congrArg Prod.fst hij)))

end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
