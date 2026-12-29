module

public import LinearCycles.TurnRecords
public import LinearCycles.SamplingScale
public import LinearCycles.SamplePartners

/-! A network for the chosen walk excludes endpoint pairs with large exterior loss. The arc sampling intensity and the degree normalization are fixed before any arc or seed is drawn. -/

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

structure Network (s : Selection ht e α ε C B u) (γ γ₀ τ ξ : ℝ) where
  T : Triple V
  E : Digraph V
  Z : Finset V
  diffuse : WalkScale X e s.size s.kernel γ ξ
  scales : SamplingScale γ γ₀ τ ξ s.size
  frame : Frame X (s.size^4) s.kernel (exp ((s.size:ℝ)^γ)) τ (massScale γ₀ s.size) T E Z
  exclude : ∀ v j w, s.turn.paths.rejected v j w → T v j w = 0

theorem network_exists (hw : WalkScale X e s.size s.kernel γ ξ)
    (hs : SamplingScale γ γ₀ τ ξ s.size) (hp : 0 < τ) (ht' : τ ≤ 1/10^6) (hx : 3*ξ ≤ τ^4) :
    Nonempty (s.Network γ γ₀ τ ξ) := by
  have hl : 2*s.turn.paths.loss ≤ (Fintype.card V:ℝ)*ξ := by
    have hu := s.turn_loss
    unfold Itinerary.loss lossLimit at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hs.mask (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  obtain ⟨T,E,Z,hf,he⟩ := passage_centers s.turn.paths hw ht hp ht' hx hs.center hs.sample hl
  exact ⟨⟨T,E,Z,hw,hs,hf,he⟩⟩

namespace Network
variable {s} (G : s.Network γ γ₀ τ ξ)

theorem rare_rates : Rates (arcRate γ₀ s.size * s.size) (Tests.joint G.T G.Z e) :=
  G.frame.rates e (mul_pos G.scales.positive (by linarith [G.scales.one]))
    G.diffuse.max_entry G.diffuse.positive G.scales.rare

theorem rates : Rates (arcRate γ₀ s.size) (Tests.joint G.T G.Z e) := by
  refine G.frame.rates e G.scales.positive G.diffuse.max_entry G.diffuse.positive
    (le_trans ?_ G.scales.rare)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right G.scales.positive.le G.scales.one) (by norm_num)) (sq_nonneg _)

def law := Sampling.sample s.turn.paths G.rates

include G

theorem normalized : 0 < arcRate γ₀ s.size * massScale γ₀ s.size :=
  mul_pos G.scales.positive G.frame.hb

theorem at_least : 1 ≤ arcRate γ₀ s.size * massScale γ₀ s.size := by
  rw [G.scales.degree]
  exact one_le_pow₀ G.scales.one

end Network
end Selection

end LinearCycles.Pieces
end
