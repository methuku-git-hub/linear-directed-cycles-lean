module

public import LinearCycles.Assignment
public import LinearCycles.DrawSetup
public import LinearCycles.NoTests

/-! Both sampling stages and a nonempty family of matching choices at the same selected scale. -/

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

structure OfferSetup (N D₂ : ℕ) : Prop where
  partners : PartnerScale N
  orders : OrderScale N D₂ (orderLength D₂)
  witnesses : WitnessScale N (orderLength D₂ + 2)
  middle : SmallMiddle N

theorem offer_setup (D₂ : ℕ) : ∀ᶠ N in atTop, OfferSetup N D₂ := by
  filter_upwards [partner_scale, order_scale D₂, witness_scale (orderLength D₂+2) (by omega),
    small_middle] with N h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

def options (N : ℕ) := ⌊offerSize N/100⌋₊

theorem OfferSetup.many {N : ℕ} (h : OfferSetup N D₂) :
    1 ≤ options N ∧ offerSize N ≤ 200*(options N:ℝ) := by
  have hh := h.witnesses.slack.scale
  have hd := h.witnesses.rate
  have he : 200 ≤ offerSize N := by linarith only [hh,hd]
  refine ⟨Nat.floor_pos.mpr (by linarith only [he]),?_⟩
  unfold options
  linarith only [he,Nat.lt_floor_add_one (offerSize N/100)]

structure Staged (hs : s.Setup γ γ₀ D₂ F₀) where
  scales : OfferSetup s.size D₂
  order : 2 ≤ arcRate γ₀ s.size * Nat.card V / 2
  x : Draw X s.turn.Ω
  colors : Bool → Finset (Arc V)
  first : G.prepared hs x colors
  wiring : ExitWiring colors
  y : ↥(G.board (turnCosts hs.ready hs.stamps) x wiring) → Bool
  positive : (Law.independent (G.offerLaw _)).mass y ≠ 0
  assigned : G.Assigned hs.ready hs.stamps wiring hs.products first y

theorem stage_from (hc : Connected X) (hξ : 3*ξ ≤ τ^4)
    (h₁ : OfferSetup s.size D₂) {x : Draw X s.turn.Ω} {R₀ : Bool → Finset (Arc V)}
    (hd : G.prepared hs x R₀) : Nonempty (G.Staged hs) := by
  obtain ⟨w⟩ := sample_wiring (G.sampled _ hd)
  obtain ⟨y,hy,_,f⟩ := G.second_with hs.ready hs.stamps hs.products w h₁.partners hd
    h₁.orders h₁.witnesses hc hξ hs.lists (noTests V _) (noTests_bounds _)
  have hn : 0 < Nat.card V := Nat.card_pos_iff.mpr ⟨⟨e⟩,inferInstance⟩
  have hh := tour_order_bound (G.weighted hc hξ hs.lists) hn G.frame.small
    (zero_lt_one.trans_le G.scales.center) G.scales.positive (by
      rw [G.scales.degree]
      exact le_trans (by norm_num) h₁.partners.large)
  exact ⟨⟨h₁,by linarith only [hh],x,R₀,hd,w,y,hy,f.some⟩⟩


end Network
end Selection

end LinearCycles.Pieces
end
