module

public import LinearCycles.AllSecond
public import LinearCycles.SecondChoice

/-! Select one pair of draws satisfying every reservation test, the sampled graph conditions, the offer tests and the matching conclusions. The order used to reveal the seeds is retained. -/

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

structure CheckedDraws (hs : s.Setup γ γ₀ D₂ F₀) (hg : γ₀ ≤ 1) (ht' : MomentRate α M ω u C t)
    (d J₀ : ℕ) where
  data : G.Staged hs
  J : ℕ → Coordinate V
  first : Stage (initialGuard G hs hg) s.p J (Fintype.card (Coordinate V)) F₀ D₂
  order : rightBlock J
  K : ℕ → ↥data.table
  second : Stage (data.nextGuard hg) s.p K (Fintype.card ↥data.table) F₀ D₂
  before : ∀ v, G.allFirst hs.ready ht' hg hs.reserve hs.stamps first d J₀ v data.x
  later : ∀ v, G.allSecond hs.ready ht' hg hs.reserve hs.stamps first second
    data.frozen data.book.allow (before v) data.y

include he in
theorem both_draws_extra (hc : Connected X) (htau : τ ≤ 1/10^40) (hξ : 3*ξ ≤ τ^4)
    (h₁ : OfferSetup s.size D₂)
    {Z : Draw X s.turn.Ω → Prop} (hZ : CanImpose G.law Z) :
    ∃ m : G.CheckedDraws hs hg ht' d J₀, Z m.data.x := by
  obtain ⟨J,s₁,ho⟩ := G.seed_order hg hs.reserve hs.ready hs.stamps he
  obtain ⟨m,ha,hz⟩ := G.first_choice_extra hs hc hg htau hξ h₁ (by decide : 8 ≤ 100) _
    (G.all_first hs.ready ht' hg hs.reserve hs.stamps s₁ he) hZ
  obtain ⟨K,s₂⟩ := m.next_order hg he
  let P := fun v => G.allSecond hs.ready ht' hg hs.reserve hs.stamps s₁ s₂ m.frozen m.book.allow (ha v)
  have hp (v : V) : Reliable (G.offerLaw _) (m.stations v) (Guards.allowance s.size 8) (P v) :=
    G.all_second hs.ready ht' hg hs.reserve hs.stamps s₁ he s₂ m.frozen m.book.allow m.first.support
      (G.saved _ _) m.sparse_first ho (bundle_count m.wiring m.table) le_rfl (ha v)
      (m.later_window hg v) (m.later_event v d)
  obtain ⟨y,hy,⟨f⟩,hb⟩ := m.reselect hc hξ (by decide : 8 ≤ 100) P hp
  exact ⟨⟨{m with y := y,positive := hy,assigned := f},J,s₁,ho,K,s₂,ha,hb⟩,hz⟩

include he in
theorem both_draws (hc : Connected X) (htau : τ ≤ 1/10^40) (hξ : 3*ξ ≤ τ^4)
    (h₁ : OfferSetup s.size D₂) : Nonempty (G.CheckedDraws hs hg ht' d J₀) := by
  obtain ⟨m,_⟩ := G.both_draws_extra hs hg ht' he hc htau hξ h₁ (trivial_extra _)
  exact ⟨m⟩



end Network
end Selection

end LinearCycles.Pieces
end
