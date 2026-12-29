module

public import LinearCycles.BothDraws
public import LinearCycles.TwiceRoot
public import LinearCycles.NetworkPair

/-! Use one weight function for the two aggregate estimates and for all the individual estimates. Positive words have positive probability before either experiment. -/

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
namespace CheckedDraws
variable {G hs hg ht'} (m : G.CheckedDraws hs hg ht' d J₀)
    {I : Type} {U : Finset I} {z : I → V} {r : ℝ}

abbrev weights := G.actual hs.ready hg hs.reserve hs.stamps m.first m.second m.data.x m.data.y
abbrev reservations := G.forbidden hs.ready hg hs.reserve hs.stamps (E' := m.data.nextGuard hg)
  m.data.x m.data.y

theorem nonnegative (b : s.Core) (o : b.words) : 0 ≤ m.weights b o :=
  m.first.final_nn m.second _ _ _ _

theorem starts {b : s.Core} {o : b.words} (ho : 0 < m.weights b o) :
    0 < b.sites.start s.size D₂ o := (m.first.final_avoids m.second ho).1

theorem carries {b : s.Core} {o : b.words} (ho : 0 < m.weights b o) :
    b.sites.law.mass o ≠ 0 := ((m.starts ho).trans_le (b.sites.start_le _ _ o).2).ne'

theorem seen {b : s.Core} {o : b.words} (ho : 0 < m.weights b o) (hv : b.hit v o ≠ 0) :
    b.sites.site v ≠ 0 := by
  apply site_nonzero (m.carries ho)
  by_contra hn
  exact hv (ite_eq_right hn)

include he in
theorem individual {q : Turn V} {z : s.turn.Ω}
    (hz : Sampling.record G.Z G.weight G.T q m.data.x = some z) (i : s.Index z) :
    (s.atIndex z i).Protected D₂ F₀ M ω t m.reservations (m.weights (s.atIndex z i)) :=
  G.covered hs.ready ht' hg hs.reserve hs.stamps m.first m.second (exponents_large he) le_rfl m.data.first.support
    (fun v => (m.before v).1) (fun v => (m.later v).1) hz i

def pairValue (v w : V) (b : s.Core) := ∑ o, m.weights b o * pairTest v w b o

theorem pair_nonneg (v w : V) (b : s.Core) : 0 ≤ m.pairValue v w b :=
  sum_nonneg fun o _ => mul_nonneg (m.nonnegative b o) (pairTest_nn _ _ _ _)

theorem local_pair {v w : V} {b : s.Core} (hv : m.pairValue v w b ≠ 0) : w ∈ s.nearSites v := by
  obtain ⟨o,_,ho⟩ := exists_ne_zero_of_sum_ne_zero hv
  have hc := lt_of_le_of_ne (m.nonnegative b o) (left_ne_zero_of_mul ho).symm
  have hp := right_ne_zero_of_mul ho
  exact b.housed (m.seen hc (left_ne_zero_of_mul hp)) w (m.seen hc (right_ne_zero_of_mul hp))

end CheckedDraws

end Network
end Selection

end LinearCycles.Pieces
end
