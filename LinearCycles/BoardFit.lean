module

public import LinearCycles.BoardPrices
public import LinearCycles.OfferBundles
public import LinearCycles.RecordSupport

/-! The actual proposed cells meet the row and column bounds. Every switch they allow has a saved turn with small total contact. -/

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
variable {R₀ : Bool → Finset (Arc V)} (w : ExitWiring R₀)
  (a₀ : PartnerScale s.size) (hd : G.FirstDraw c D₂ n x R₀)

def fit (x : Draw X s.turn.Ω) (A : Finset (Arc V)) (q : Turn V) :=
  ends q ⊆ A ∧ Sampling.record G.Z G.weight G.T q x ≠ none ∧
    burden s.size A (G.payment c x) q ≤ partnerCap s.size

include hd a₀ in
theorem board_loss : Wiring.LossAtMost start finish (G.board c x w) (degreeScale s.size/1000) := by
  refine w.discard_bound finish G.degree_pos.le (fun i => ⟨?_,?_⟩)
  · exact G.few_blocked c a₀ hd i fun q h =>
      ⟨((at_row _ i q).mp h).1,.inl ((at_row _ i q).mp h).2⟩
  exact G.few_blocked c a₀ hd i fun q h =>
    ⟨((at_col _ i q).mp h).1,.inr ((at_col _ i q).mp h).2⟩

include hd

theorem color_active (i : Active R₀) : ∃ d, color X d i.val (choices x i.val) := by
  rcases mem_union.mp i.property with h|h
  · exact ⟨false,hd.colored _ _ h⟩
  exact ⟨true,hd.colored _ _ h⟩

theorem board_fit {i : ↥(G.board c x w)} {q : Turn V} (hq : q ∈ bundles w (G.board c x w) i) :
    G.fit c x (unionArcs R₀) q := by
  have hu := (bundle_ends w hq).1
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨hc,hb⟩ := w.option_good finish i.property hp
  have h : ¬ G.unusable c x (unionArcs R₀) (Tests.pair p) :=
    fun h => hb (mem_filter.mpr ⟨hc,h⟩)
  unfold unusable unfit at h
  obtain ⟨he,h'⟩ := not_or.mp h
  obtain ⟨hf,hg⟩ := not_or.mp h'
  refine ⟨hu,?_,le_of_not_gt hg⟩
  have hs := G.sampled c hd
  have hl : Legal G.Z G.weight (Tests.pair p) :=
    ⟨active_mem hs p.1,active_mem hs p.2,(mem_filter.mp hc).2,he⟩
  intro hn
  apply hf
  dsimp only
  rw [failure_exact s.turn.paths G.frame G.rates G.exclude hd.support hl
    (G.color_active c hd p.1) (G.color_active c hd p.2),ite_eq_left hn]

end Network
end Selection

end LinearCycles.Pieces
end
