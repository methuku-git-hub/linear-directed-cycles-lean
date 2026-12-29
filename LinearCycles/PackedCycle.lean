module

public import LinearCycles.TurnLevels
public import LinearCycles.ProtectedCost

/-! From any positive disjoint choice on the actual tour obtain one simple directed cycle with the claimed linear lower bound. The loss depends only on the earlier gap cutoff and the fixed sampling density. -/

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
namespace PairedTour
variable {G hs hg ht'} {c₀ : ℝ} (p : G.PairedTour hs hg ht' d J₀ c₀)
open Sites Allocation
variable {i j : p.slots} {v : V}
open Sampling.Returns Cuts Extraction
variable {p}
namespace Packing
variable (w : p.Packing) {l : s.Index (p.record i)}

include w he

theorem cycle (hh : 4 ≤ p.size) (hn : 16 ≤ s.size) (hb : 10000*gapStart u ≤ s.size)
    (hf : p.FewReturns) :
    ∃ c : Cycle X, γ₀ / (32 * ((gapStart u:ℝ) + 1)) * Nat.card V ≤ c.length := by
  have hg' : 10000*s.p.cutoff ≤ s.size := by rw [s.longest.plan.cutoff]; exact hb
  choose A ha hA using w.link he hg'
  rw [← s.longest.plan.cutoff,Nat.card_eq_fintype_card]
  refine level_cycle γ₀ s.p.cutoff hh A p.junction ha (w.separated he hA)
    s.size hn p.safe ?_ (fun i hi => w.safe_levels he hA hh hi)
  have hu := p.many_safe hn hf
  have hp : 0 < (s.size:ℝ) := by exact_mod_cast (by omega : 0 < s.size)
  rw [arcRate,Nat.card_eq_fintype_card,div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ) < 4),
    div_le_iff₀ hp] at hu
  rw [mul_comm (p.safe.card:ℝ) 4] at hu
  exact hu

end Packing
end PairedTour


end Network
end Selection

end LinearCycles.Pieces
end
